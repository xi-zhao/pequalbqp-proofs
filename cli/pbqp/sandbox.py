"""Sandboxed container & local/remote Lean checker execution for pbqp setup and pbqp check."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

from .core import DeskClient, Refusal, load_lease, load_settings, save_check

_TYPED_KINDS = frozenset({"value", "search"})
_NAT_RE = r"(?:0|[1-9][0-9]{0,3})"
_CLAIM_HEADER = "-- PBQP "


def _checker_image_ref(settings: dict) -> str:
    img = os.environ.get("PBQP_CHECKER_IMAGE", "").strip() or str(settings.get("checker_image", "ghcr.io/xi-zhao/pequalbqp-checker"))
    digest = os.environ.get("PBQP_CHECKER_DIGEST", "").strip() or str(settings.get("checker_digest", "")).strip()
    if digest and "@" not in img:
        return f"{img}@{digest}"
    return img


def _find_repo_root() -> Path | None:
    """Locate a local PEqualBQP checkout if present (for optional local fallback without container)."""
    candidates = []
    pbqp_home = os.environ.get("PBQP_HOME", "").strip()
    if pbqp_home:
        candidates.append(Path(pbqp_home).expanduser())
    cwd = Path.cwd().resolve()
    candidates.extend([cwd, *cwd.parents])
    for cand in candidates:
        if (cand / "tools" / "checker_entry.py").is_file() and (cand / "lean" / "PEqualBQP" / "Defs.lean").is_file():
            return cand
    return None


def _runtime_memory_bytes(runtime: str) -> int | None:
    try:
        if runtime == "docker":
            out = subprocess.check_output(
                ["docker", "info", "--format", "{{.MemTotal}}"],
                stderr=subprocess.DEVNULL,
                text=True,
                timeout=10,
            ).strip()
            return int(out) if out.isdigit() else None
        if runtime == "podman":
            out = subprocess.check_output(
                ["podman", "info", "--format", "{{.Host.MemTotal}}"],
                stderr=subprocess.DEVNULL,
                text=True,
                timeout=10,
            ).strip()
            return int(out) if out.isdigit() else None
    except (OSError, subprocess.SubprocessError, ValueError):
        return None
    return None


def _runtime_daemon_ok(runtime: str) -> bool:
    try:
        res = subprocess.run(
            [runtime, "info"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=10,
        )
        return res.returncode == 0
    except (OSError, subprocess.SubprocessError):
        return False


def _image_present(runtime: str, image_ref: str) -> bool:
    try:
        res = subprocess.run(
            [runtime, "image", "inspect", image_ref],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=10,
        )
        return res.returncode == 0
    except (OSError, subprocess.SubprocessError):
        return False


def _elan_extra_path() -> str:
    elan_bins = []
    if os.environ.get("ELAN_HOME"):
        elan_bins.append(str(Path(os.environ["ELAN_HOME"]) / "bin"))
    elan_bins.append(str(Path.home() / ".elan" / "bin"))
    return os.pathsep.join([p for p in elan_bins if p] + [os.environ.get("PATH", "")])


def _strip_lean_comments(src: str) -> str:
    """Strip Lean line (--) and nested block (/- ... -/) comments while preserving string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        c = src[i]
        if src.startswith("/-", i):
            start, depth, i = i, 1, i + 2
            while i < n and depth:
                if src.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif src.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            if depth:
                raise Refusal("guard", fact="Unterminated Lean block comment ('/-' without '-/').", exit_code=1)
            out.append("".join("\n" if ch == "\n" else " " for ch in src[start:i]))
            continue
        if src.startswith("--", i):
            nl = src.find("\n", i)
            i = n if nl < 0 else nl
            continue
        if c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i : j + 1])
            i = j + 1
            continue
        out.append(c)
        i += 1
    return "".join(out)


_STATIC_SORRY_RE = re.compile(r"(?<![A-Za-z0-9_'])(?:sorry|admit)(?![A-Za-z0-9_'])")
_STATIC_AXIOM_RE = re.compile(r"(?<![A-Za-z0-9_'])axiom(?![A-Za-z0-9_'])")
_STATIC_FORBIDDEN_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:unsafe|implemented_by|extern|native_decide|bv_decide|run_cmd|run_tac|run_elab|run_meta|by_elab|include_str|lcProof|lcUnreachable)(?![A-Za-z0-9_'])"
)
_STATIC_TOP_THM_RE = re.compile(r"^\s*theorem\s+(PEqualBQP\.Outside\.[A-Za-z0-9_]+)(?![A-Za-z0-9_'!?.])", re.M)


def static_preflight_check(unit: dict, mode: str, lean_src: str, lean_bytes: bytes) -> None:
    """Fast pure-Python static guard (zero Docker/Lean required) catching sorry, axioms, and missing theorem declarations."""
    if not lean_src.strip():
        raise Refusal("guard", fact="Proof file is empty.", exit_code=1)
    if len(lean_bytes) > 512 * 1024:
        raise Refusal("too-big", fact=f"Proof file is {len(lean_bytes)} bytes (limit 524288 bytes).", exit_code=1)
    # Validate line-1 '-- PBQP <claim>' header for typed value/search units.
    compute_kernel_statement(unit, lean_bytes)
    stripped = _strip_lean_comments(lean_src)
    if _STATIC_SORRY_RE.search(stripped):
        raise Refusal(
            "sorry",
            fact="Proof contains 'sorry' or 'admit' (caught by instant local static check).",
            exit_code=1,
        )
    if _STATIC_AXIOM_RE.search(stripped):
        raise Refusal(
            "axiom",
            fact="Proof declares a custom 'axiom' (only propext, Classical.choice, and Quot.sound are allowed).",
            exit_code=1,
        )
    bad = _STATIC_FORBIDDEN_RE.search(stripped)
    if bad:
        raise Refusal(
            "guard",
            fact=f"Proof uses forbidden token {bad.group(0)!r} (caught by instant local static check).",
            exit_code=1,
        )
    if not _STATIC_TOP_THM_RE.search(stripped):
        raise Refusal(
            "no-theorem",
            fact="No top-level 'theorem PEqualBQP.Outside.<Name>' declaration found in proof file.",
            exit_code=1,
        )


def detect_environment() -> dict:
    """Inspect Docker/Podman availability, host memory, checker image, and local fallback."""
    settings = load_settings()
    image_ref = _checker_image_ref(settings)
    min_mem = int(settings.get("runtime_memory_min_bytes", 8053063680))
    forced = os.environ.get("PBQP_CONTAINER_RUNTIME", "").strip().lower()

    runtime = None
    runtime_ready = False
    mem_bytes = None
    image_present = False

    if forced != "none":
        order = [forced] if forced in ("docker", "podman") else ["docker", "podman"]
        for cand in order:
            if shutil.which(cand):
                if _runtime_daemon_ok(cand):
                    runtime = cand
                    runtime_ready = True
                    mem_bytes = _runtime_memory_bytes(cand)
                    image_present = _image_present(cand, image_ref)
                    break
                elif runtime is None:
                    runtime = cand

    repo_root = _find_repo_root()
    extra_path = _elan_extra_path()
    elan_path = shutil.which("lake", path=extra_path) or shutil.which("elan", path=extra_path)
    node_path = shutil.which("node", path=extra_path)
    local_ready = bool(repo_root and elan_path and node_path)

    return {
        "runtime": runtime,
        "runtime_ready": runtime_ready,
        "memory_bytes": mem_bytes,
        "memory_min_bytes": min_mem,
        "low_memory": bool(runtime_ready and mem_bytes is not None and mem_bytes < min_mem),
        "image": image_ref,
        "image_present": image_present,
        "local_fallback": {
            "available": local_ready,
            "repo_root": str(repo_root) if repo_root else None,
            "lake": elan_path,
            "node": node_path,
        },
        "remote_preflight_available": True,
    }


def setup_environment(*, pull: bool = False) -> dict:
    """Check runtime readiness; succeed in remote-only mode when Docker/local Lean are absent unless --pull was requested."""
    env = detect_environment()
    settings = load_settings()
    if env["runtime_ready"]:
        if env["low_memory"]:
            gib = round((env["memory_bytes"] or 0) / (1024**3), 2)
            raise Refusal(
                "low-runtime-memory",
                fact=f"{env['runtime']} reports {gib} GiB memory (minimum 7.5 GiB / 8 GB recommended).",
            )
        if pull and not env["image_present"]:
            timeout = int(settings.get("pull_timeout_s", 1800))
            try:
                proc = subprocess.run(
                    [env["runtime"], "pull", env["image"]],
                    capture_output=True,
                    text=True,
                    timeout=timeout,
                )
            except (OSError, subprocess.SubprocessError) as exc:
                raise Refusal("no-runtime", fact=f"Failed to pull {env['image']}: {exc}") from None
            if proc.returncode != 0:
                err = (proc.stderr or proc.stdout or "").strip()[:240]
                raise Refusal("no-runtime", fact=f"Container pull failed for {env['image']}: {err}")
            env["image_present"] = _image_present(env["runtime"], env["image"])
        env["mode"] = "container"
        env["ready"] = True
        return env

    if pull:
        raise Refusal(
            "no-runtime",
            fact="Cannot pull container checker image because neither Docker nor Podman is running.",
            fix="Start Docker/Podman to pull the optional offline checker image, or run 'pbqp setup' without --pull to use cloud judging directly.",
        )

    if env["local_fallback"]["available"]:
        env["mode"] = "local-fallback"
        env["ready"] = True
        return env

    # Docker and local Lean are optional: built-in static guard + cloud Lean 4 judge work out of the box!
    env["mode"] = "remote-only"
    env["ready"] = True
    return env


def _search_shard(unit: dict) -> list[int]:
    bounds = unit.get("search_range")
    if (
        not isinstance(bounds, list)
        or len(bounds) != 2
        or not all(type(n) is int for n in bounds)
        or not 0 <= bounds[0] < bounds[1] <= 10000
        or not unit["statement"].startswith(f"fun i : ℕ => {bounds[0]} ≤ i ∧ i < {bounds[1]} ∧ ")
    ):
        raise Refusal("bad-request", fact="Unit has invalid search_range.")
    return bounds


def compute_kernel_statement(unit: dict, proof_bytes: bytes) -> str:
    """Compute exact Lean kernel statement (handling typed value/search units)."""
    kind = unit.get("kind")
    predicate = unit["statement"]
    if kind not in _TYPED_KINDS:
        return predicate
    lines = proof_bytes.splitlines()
    prefix = _CLAIM_HEADER.encode("ascii")
    if not lines or not lines[0].startswith(prefix) or any(line.lstrip(b" \t").startswith(prefix) for line in lines[1:]):
        raise Refusal(
            "statement",
            fact="Typed unit proof must start with '-- PBQP <claim>' on line 1.",
            fix="Add '-- PBQP value <N>' or '-- PBQP found <N>' / '-- PBQP exhausted' as line 1.",
            exit_code=1,
        )
    try:
        claim = lines[0][len(prefix):].decode("ascii")
    except UnicodeDecodeError:
        raise Refusal("statement", fact="Claim header on line 1 must be ASCII.", exit_code=1) from None
    if kind == "search":
        lo, hi = _search_shard(unit)
        if claim == "exhausted":
            return f"∀ i : ℕ, ¬ (({predicate}) i)"
        op = "found"
    else:
        op = "value"
    m = re.fullmatch(op + " (" + _NAT_RE + ")", claim)
    if not m:
        raise Refusal("statement", fact=f"Expected '{op} <0..9999>' in line-1 claim.", exit_code=1)
    if op == "found" and not lo <= int(m[1]) < hi:
        raise Refusal("statement", fact=f"Search code {m[1]} is outside assigned range [{lo}, {hi}).", exit_code=1)
    return f"({predicate}) {m[1]}"


def _resolve_mode(unit: dict, requested_mode: str | None, *, is_split_json: bool = False) -> str:
    if requested_mode:
        mode = requested_mode
    elif is_split_json:
        mode = "reduce"
    elif unit.get("kind") == "refute":
        mode = "refute"
    else:
        mode = "check"
    if mode == "reduce" and not unit.get("reductions"):
        raise Refusal("bad-request", fact=f"Unit {unit['id']} does not support reductions.")
    if mode == "refute" and not (unit.get("refutation") or unit.get("kind") == "refute"):
        raise Refusal("bad-request", fact=f"Unit {unit['id']} does not support refutation.")
    if mode == "check" and unit.get("kind") not in ("prove", "value", "search"):
        raise Refusal("bad-request", fact=f"Unit {unit['id']} requires --refute or --reduce.")
    return mode


def load_proof_input(file_path: str, unit: dict, requested_mode: str | None) -> tuple[str, dict | None, str, bytes]:
    """Load either a .lean proof file or a split.json reduction bundle."""
    p = Path(file_path).expanduser()
    if not p.is_file():
        raise Refusal("bad-request", fact=f"Proof file not found: {file_path}")
    try:
        raw_bytes = p.read_bytes()
    except OSError as exc:
        raise Refusal("bad-request", fact=f"Cannot read {file_path}: {exc}") from None

    is_json = p.suffix.lower() == ".json"
    split_obj = None
    if is_json:
        try:
            parsed = json.loads(raw_bytes.decode("utf-8"))
        except (ValueError, UnicodeDecodeError) as exc:
            raise Refusal("bad-request", fact=f"Invalid split.json ({file_path}): {exc}") from None
        if not isinstance(parsed, dict) or parsed.get("pbqp_split") != 1:
            raise Refusal("bad-request", fact="split.json must be a JSON object with pbqp_split=1.")
        if parsed.get("parent") != unit["id"]:
            raise Refusal("bad-request", fact=f"split.json parent {parsed.get('parent')!r} != {unit['id']!r}.")
        children = parsed.get("children")
        if not isinstance(children, list) or len(children) < 2:
            raise Refusal("bad-request", fact="split.json requires 2..4 distinct child propositions.")
        if len(children) > 4:
            raise Refusal("over-fanout", fact=f"split.json has {len(children)} children; maximum fanout is 4.")
        lean_src = parsed.get("lean")
        if not isinstance(lean_src, str) or not lean_src.strip():
            raise Refusal("bad-request", fact="split.json must include a non-empty 'lean' reduction source string.")
        split_obj = parsed
        mode = _resolve_mode(unit, requested_mode, is_split_json=True)
        lean_bytes = lean_src.encode("utf-8")
        return mode, split_obj, lean_src, lean_bytes

    mode = _resolve_mode(unit, requested_mode, is_split_json=False)
    try:
        lean_src = raw_bytes.decode("utf-8")
    except UnicodeDecodeError:
        raise Refusal("guard", fact="Proof file is not valid UTF-8 text.", exit_code=1) from None
    return mode, None, lean_src, raw_bytes


def _run_checker_process(cmd: list[str], *, timeout_s: int, proof_sha256: str, env_vars: dict[str, str] | None = None) -> dict:
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s, env=env_vars)
    except subprocess.TimeoutExpired:
        raise Refusal("timeout", fact=f"Checker timed out after {timeout_s}s.", exit_code=1) from None
    except OSError as exc:
        raise Refusal("checker-fault", fact=f"Failed to invoke checker process: {exc}", exit_code=3) from None

    verdict_line = None
    for line in reversed(proc.stdout.splitlines()):
        s = line.strip()
        if s.startswith("{") and s.endswith("}"):
            verdict_line = s
            break
    if verdict_line is None:
        detail = (proc.stderr or proc.stdout or "").strip()[:300]
        raise Refusal(
            "checker-fault",
            fact=detail or f"Checker exited {proc.returncode} without a pbqp-verdict/1 JSON line.",
            exit_code=3,
        )
    try:
        verdict = json.loads(verdict_line)
    except ValueError as exc:
        raise Refusal("checker-fault", fact=f"Malformed checker verdict JSON: {exc}", exit_code=3) from None
    outcome = verdict.get("verdict")
    if outcome == "accepted" and proc.returncode == 0:
        if verdict.get("proof_sha256") and verdict["proof_sha256"] != proof_sha256:
            raise Refusal("checker-fault", fact="Checker verdict proof_sha256 mismatch.", exit_code=3)
        return verdict
    if outcome == "rejected" or proc.returncode == 1:
        rc = str(verdict.get("reason_code") or "kernel")
        raise Refusal(
            rc,
            fact=str(verdict.get("fact") or "Checker rejected proof."),
            fix=verdict.get("fix") or None,
            exit_code=1,
            details=verdict,
        )
    raise Refusal(
        "checker-fault",
        fact=str(verdict.get("fact") or f"Checker fault (exit {proc.returncode})."),
        fix=verdict.get("fix") or None,
        exit_code=3,
        details=verdict,
    )


def _run_remote_preflight(
    client: DeskClient,
    unit: dict,
    mode: str,
    split_obj: dict | None,
    lean_src: str,
    lean_bytes: bytes,
    proof_sha256: str,
    statement_sha256: str,
    *,
    lease_id: str | None = None,
    auto_fallback: bool = False,
) -> dict:
    """Run instant local static guard (catches sorry/axioms offline) then Desk dry_run preflight."""
    static_preflight_check(unit, mode, lean_src, lean_bytes)
    lid = lease_id
    if not lid:
        saved = load_lease(client.origin, unit["id"])
        lid = saved.get("id") if saved else None
    if not lid:
        raise Refusal(
            "no-live-lease",
            fact=f"Remote preflight requires an active lease for {unit['id']}.",
            fix=f"Run 'pbqp take {unit['id']}' (or 'pbqp next') first — no Docker needed.",
        )
    payload: dict = {
        "lease": lid,
        "unit": unit["id"],
        "kind": mode,
        "content": lean_src,
        "dry_run": True,
    }
    if split_obj is not None:
        payload["split_json"] = {k: v for k, v in split_obj.items() if k != "lean"}
    res = client.request_json("/desk/handin", body=payload, auth=True)
    backend = "remote-preflight"
    save_check(
        client.origin,
        unit["id"],
        {
            "unit_id": unit["id"],
            "mode": mode,
            "proof_sha256": proof_sha256,
            "statement_sha256": statement_sha256,
            "local_pass": False,
            "remote_preflight": True,
            "static_pass": True,
            "backend": backend,
            "checked_at": int(time.time()),
        },
    )
    return {
        "unit_id": unit["id"],
        "mode": mode,
        "remote": True,
        "auto_remote": auto_fallback,
        "backend": backend,
        "proof_sha256": proof_sha256,
        "statement_sha256": statement_sha256,
        **res,
    }


def check_unit(
    client: DeskClient,
    unit: dict,
    file_path: str,
    *,
    requested_mode: str | None = None,
    remote: bool = False,
    lease_id: str | None = None,
) -> dict:
    """Verify a proof or split.json locally in container/Lean sandbox, or auto-fallback to static guard + remote preflight."""
    mode, split_obj, lean_src, lean_bytes = load_proof_input(file_path, unit, requested_mode)
    proof_sha256 = hashlib.sha256(lean_bytes).hexdigest()
    statement_sha256 = hashlib.sha256(unit["statement"].encode("utf-8")).hexdigest()
    settings = load_settings()

    if remote:
        return _run_remote_preflight(
            client,
            unit,
            mode,
            split_obj,
            lean_src,
            lean_bytes,
            proof_sha256,
            statement_sha256,
            lease_id=lease_id,
            auto_fallback=False,
        )

    env = detect_environment()
    use_container = bool(env["runtime_ready"] and env["image_present"])
    use_local_fallback = bool(not use_container and env["local_fallback"]["available"])

    if not use_container and not use_local_fallback:
        # No Docker/Podman image or local Lean checkout: run instant static check + remote preflight seamlessly!
        return _run_remote_preflight(
            client,
            unit,
            mode,
            split_obj,
            lean_src,
            lean_bytes,
            proof_sha256,
            statement_sha256,
            lease_id=lease_id,
            auto_fallback=True,
        )

    kernel_stmt = compute_kernel_statement(unit, lean_bytes)
    kernel_mode = "check" if unit.get("kind") == "refute" and mode == "refute" else mode
    timeout_s = int(settings.get("check_timeout_split_s", 3600) if mode == "reduce" else settings.get("check_timeout_s", 1800))
    allowed_imports = " ".join(unit.get("imports") or ["PEqualBQP.Defs"])

    with tempfile.TemporaryDirectory(prefix="pbqp-check-") as tmp:
        tmp_dir = Path(tmp)
        proof_tmp = tmp_dir / "proof.lean"
        stmt_tmp = tmp_dir / "statement.txt"
        proof_tmp.write_bytes(lean_bytes)
        stmt_tmp.write_text(kernel_stmt, encoding="utf-8")

        if use_container:
            if env["low_memory"]:
                raise Refusal("low-runtime-memory", fact="Container runtime has less than 8 GB of memory.")
            cmd = [
                env["runtime"],
                "run",
                "--rm",
                "--network=none",
                "--read-only",
                f"--memory={settings.get('check_memory', '12g')}",
                f"--cpus={settings.get('check_cpus', '2')}",
                f"--pids-limit={settings.get('check_pids', 512)}",
                f"--tmpfs=/tmp:rw,nosuid,nodev,size={settings.get('check_tmp', '2g')}",
                "-e",
                f"PEQUALBQP_ALLOWED_IMPORTS={allowed_imports}",
                "-v",
                f"{proof_tmp.resolve()}:/work/proof.lean:ro",
                "-v",
                f"{stmt_tmp.resolve()}:/work/statement.txt:ro",
                env["image"],
                "/work/proof.lean",
                "/work/statement.txt",
                kernel_mode,
            ]
            backend = f"container:{env['runtime']}"
            verdict = _run_checker_process(cmd, timeout_s=timeout_s, proof_sha256=proof_sha256)
        else:
            repo_root = env["local_fallback"]["repo_root"]
            checker_py = str(Path(repo_root) / "tools" / "checker_entry.py")
            import sys
            py_exe = sys.executable or os.environ.get("PYTHON", "python3")
            cmd = [
                py_exe,
                "-I",
                checker_py,
                str(proof_tmp),
                str(stmt_tmp),
                kernel_mode,
                "--repo-root",
                str(repo_root),
            ]
            backend = "local-fallback"
            child_env = dict(os.environ, PEQUALBQP_ALLOWED_IMPORTS=allowed_imports, PATH=_elan_extra_path())
            verdict = _run_checker_process(cmd, timeout_s=timeout_s, proof_sha256=proof_sha256, env_vars=child_env)

    if split_obj is not None and mode == "reduce":
        lean_children = verdict.get("children") or []
        if lean_children and list(lean_children) != list(split_obj["children"]):
            raise Refusal(
                "reduce-child",
                fact="split.json children do not match the Lean theorem premises emitted by checker.",
                fix="Align split.json['children'] exactly with the Lean theorem premises.",
                exit_code=1,
            )

    save_check(
        client.origin,
        unit["id"],
        {
            "unit_id": unit["id"],
            "mode": mode,
            "proof_sha256": proof_sha256,
            "statement_sha256": statement_sha256,
            "local_pass": True,
            "backend": backend,
            "verdict": verdict,
            "checked_at": int(time.time()),
        },
    )
    return {
        "unit_id": unit["id"],
        "mode": mode,
        "backend": backend,
        "proof_sha256": proof_sha256,
        "statement_sha256": statement_sha256,
        "verdict": verdict,
    }
