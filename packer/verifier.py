"""Authoritative Lean 4 verification gate (`tools/file-guard.py` + `tools/check-lean.mjs reduce`)."""

from __future__ import annotations

import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from desk import frozen, reductions
from fleet.runner import _kill_process_group

from .models import (
    CHECKLEMMA_MAX_CHILD_CHARS,
    CHILD_BASE_PRICE,
    DEFAULT_MAX_CHILD_CHARS,
    FrozenChild,
    KernelVerdict,
    UnitCandidate,
)

_CHILDREN_RE = re.compile(r"^CHILDREN (\d+)$")
_CHILD_RE = re.compile(r"^CHILD (\d+) (.+)$")
_MANIFEST_RE = re.compile(r"^MANIFEST (\{.*\})$")
_STDIN_ERR_LINE_RE = re.compile(r"^<stdin>:(\d+):\d+:\s*error:", re.MULTILINE)


def _tool_env() -> dict[str, str]:
    env = dict(os.environ)
    elan_bin = str(Path.home() / ".elan" / "bin")
    path = env.get("PATH", "")
    parts = path.split(os.pathsep) if path else []
    if elan_bin not in parts:
        env["PATH"] = elan_bin + (os.pathsep + path if path else "")
    return env


def _repo_lock_path(repo_root: Path) -> Path:
    digest = hashlib.sha256(str(Path(repo_root).resolve()).encode("utf-8")).hexdigest()[:16]
    return Path(tempfile.gettempdir()) / f"pequalbqp-packer-{digest}.lock"


def _direct_lean_path(repo_root: Path) -> str:
    lean_dir = Path(repo_root) / "lean"
    lib_dirs: list[Path] = []
    proj_lib = lean_dir / ".lake" / "build" / "lib" / "lean"
    if proj_lib.is_dir():
        lib_dirs.append(proj_lib)
    pkg_root = lean_dir / ".lake" / "packages"
    if pkg_root.is_dir():
        for pkg in sorted(pkg_root.iterdir()):
            d = pkg / ".lake" / "build" / "lib" / "lean"
            if d.is_dir():
                lib_dirs.append(d)
    return os.pathsep.join(str(p) for p in lib_dirs)


def probe_trivial_children(
    repo_root: Path,
    child_statements: list[str] | tuple[str, ...],
    *,
    imports: tuple[str, ...] = ("PEqualBQP.Defs",),
    timeout_s: float = 60.0,
) -> tuple[bool, list[int], str]:
    """Mechanically test whether any child is proved by one-line Lean 4 tactics.

    Returns (probe_ran, trivial_indices, diagnostic).
    If `lean` or prebuilt `.olean` libraries are absent, returns (False, [], reason)
    so unit tests without Lean builds are not misclassified.
    """
    if not child_statements:
        return True, [], ""
    repo = Path(repo_root).resolve()
    lean_dir = repo / "lean"
    lean_path = _direct_lean_path(repo)
    if not lean_path:
        return False, [], "prebuilt .lake/build/lib/lean directories unavailable"

    header = [*(f"import {imp}" for imp in imports), "set_option linter.unusedTactic false", "set_option linter.unreachableTactic false"]
    header_end = len(header)
    lines = list(header)
    decl_spans: dict[int, tuple[int, int]] = {}
    tactic = (
        "first | trivial | rfl | decide | (simp; done) | omega "
        "| (intros; first | trivial | rfl | assumption | decide | (simp; done) | omega) "
        "| exact PEqualBQP.UniformLanguages.uniformNand_subset_BQP"
    )
    for idx, stmt in enumerate(child_statements, 1):
        lines.append("set_option maxHeartbeats 20000 in")
        decl_start = len(lines) + 1
        stmt_joined = (stmt or "").replace("\r\n", "\n").replace("\r", "\n")
        decl_lines = f"theorem _pbqp_trivial_probe_{idx} : ({stmt_joined}) := by {tactic}".split("\n")
        lines.extend(decl_lines)
        decl_spans[idx] = (decl_start, len(lines))
    src = "\n".join(lines) + "\n"

    env = _tool_env()
    env["LEAN_PATH"] = lean_path
    try:
        proc = subprocess.run(
            ["lean", "--stdin"],
            cwd=str(lean_dir),
            input=src,
            text=True,
            capture_output=True,
            env=env,
            timeout=timeout_s,
        )
    except (FileNotFoundError, subprocess.TimeoutExpired, OSError) as exc:
        return False, [], f"triviality probe could not run: {exc}"

    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    err_lines = {int(m.group(1)) for m in _STDIN_ERR_LINE_RE.finditer(combined)}
    if any(ln <= header_end for ln in err_lines):
        return False, [], f"triviality probe import/header failed: {combined.strip()[:400]}"
    if proc.returncode != 0 and not err_lines:
        return False, [], f"triviality probe exited {proc.returncode} without line diagnostics: {combined.strip()[:400]}"

    trivial = [
        idx
        for idx, (lo, hi) in sorted(decl_spans.items())
        if not any(lo <= ln <= hi for ln in err_lines)
    ]
    diag = (
        f"mechanically proved trivial by one-line Lean tactic: child indices {trivial}"
        if trivial
        else ""
    )
    return True, trivial, diag


def parse_check_lean_output(
    stdout: str,
    *,
    parent_statement: str,
    imports: tuple[str, ...],
    environment_sha256: str,
    practice_only: bool,
    max_child_chars: int = DEFAULT_MAX_CHILD_CHARS,
) -> tuple[bool, str, tuple[FrozenChild, ...], dict]:
    """Parse and cryptographically validate stdout of `tools/check-lean.mjs ... reduce`."""
    lines = [ln.rstrip("\r") for ln in (stdout or "").splitlines() if ln.strip()]
    if not lines:
        return False, "empty output from check-lean.mjs", (), {}

    status_line = lines[-1]
    if any(ln.startswith("REJECTED") for ln in lines) or not status_line.startswith("ACCEPTED (reduce):"):
        rej = next((ln for ln in reversed(lines) if ln.startswith("REJECTED")), status_line)
        return False, rej, (), {}

    declared_count: int | None = None
    child_map: dict[int, str] = {}
    manifest: dict | None = None

    for line in lines[:-1]:
        m_cnt = _CHILDREN_RE.fullmatch(line)
        if m_cnt:
            declared_count = int(m_cnt.group(1))
            continue
        m_child = _CHILD_RE.fullmatch(line)
        if m_child:
            idx = int(m_child.group(1))
            if idx in child_map:
                return False, f"duplicate CHILD index {idx} in checker output", (), {}
            child_map[idx] = m_child.group(2)
            continue
        m_man = _MANIFEST_RE.fullmatch(line)
        if m_man:
            try:
                parsed = json.loads(m_man.group(1))
            except json.JSONDecodeError as exc:
                return False, f"malformed MANIFEST JSON: {exc}", (), {}
            if isinstance(parsed, dict):
                manifest = parsed

    if declared_count is None or declared_count != len(child_map):
        return (
            False,
            f"checker CHILD count mismatch (declared={declared_count}, parsed={len(child_map)})",
            (),
            manifest or {},
        )
    if manifest is None:
        return False, "checker output missing MANIFEST line", (), {}

    expected_indices = list(range(1, declared_count + 1))
    if sorted(child_map) != expected_indices:
        return False, f"non-contiguous CHILD indices: {sorted(child_map)}", (), manifest

    char_limit = max(100, min(CHECKLEMMA_MAX_CHILD_CHARS, int(max_child_chars)))
    child_texts = [child_map[i] for i in expected_indices]
    for i, text in enumerate(child_texts, 1):
        if text.strip() == "True":
            return False, f"child {i} is trivial (`True`)", (), manifest
        if len(text) > char_limit:
            return (
                False,
                f"REJECTED (verifiability-bloat): child {i} prints as {len(text)} chars (limit {char_limit}); "
                "simplify statement for fast unambiguous verification",
                (),
                manifest,
            )

    evidence = {
        "environment": environment_sha256,
        "imports": list(imports),
        "children": child_texts,
        "statement": parent_statement,
        "practice_only": bool(practice_only),
    }
    if not reductions.check_evidence(evidence):
        return False, "reduction evidence failed desk.reductions.check_evidence validation", (), manifest

    frozen_children: list[FrozenChild] = []
    for idx, text in enumerate(child_texts, 1):
        spec = frozen.child(text, list(imports), environment_sha256, bool(practice_only))
        frozen_children.append(
            FrozenChild(
                index=idx,
                id=spec["id"],
                statement=spec["statement"],
                base_price=0 if practice_only else CHILD_BASE_PRICE,
                imports=tuple(spec["imports"]),
                environment=spec["environment"],
                practice_only=bool(spec["practice_only"]),
            )
        )

    return True, status_line, tuple(frozen_children), manifest


def _cleanup_transient_build_outputs(repo_root: Path, module: str) -> None:
    rel_parts = module.split(".")
    build_lib = Path(repo_root) / "lean" / ".lake" / "build" / "lib" / "lean"
    if not build_lib.is_dir():
        return
    base = build_lib.joinpath(*rel_parts)
    for suffix in (".olean", ".ilean", ".trace", ".c", ".o", ".hash"):
        p = base.with_suffix(suffix)
        try:
            p.unlink(missing_ok=True)
        except OSError:
            pass


def run_file_guard(repo_root: Path, lean_file: Path, imports: tuple[str, ...]) -> tuple[bool, str]:
    cmd = [sys.executable, "-I", str(Path(repo_root) / "tools" / "file-guard.py"), str(lean_file), *imports]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
    if proc.returncode == 0:
        return True, ""
    msg = (proc.stderr or proc.stdout or f"file-guard exited {proc.returncode}").strip()
    return False, msg


def _run_checker_subprocess(
    cmd: list[str], *, cwd: Path, env: dict[str, str], timeout_s: float
) -> tuple[int, str, str, bool]:
    """Run check-lean.mjs in an isolated process group so timeouts send SIGTERM first (clearing check.lock)."""
    proc = subprocess.Popen(
        cmd,
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=True,
    )
    try:
        stdout, stderr = proc.communicate(timeout=timeout_s)
        return proc.returncode, stdout or "", stderr or "", False
    except subprocess.TimeoutExpired:
        _kill_process_group(proc)
        try:
            stdout, stderr = proc.communicate(timeout=2)
        except subprocess.TimeoutExpired:
            stdout, stderr = "", ""
        return 124, stdout or "", stderr or "", True


def verify_reduction_source(
    repo_root: Path,
    unit: UnitCandidate,
    *,
    module: str,
    rel_path: str,
    lean_source: str,
    checker_timeout_s: float = 1200.0,
    max_child_chars: int = DEFAULT_MAX_CHILD_CHARS,
    check_nontrivial: bool = True,
    keep_file: bool = False,
    allow_existing: bool = False,
) -> KernelVerdict:
    """Verify a candidate reduction file with `tools/file-guard.py` and `tools/check-lean.mjs reduce`.

    Transient candidate files are written under an exclusive repo lock and removed on exit
    unless `keep_file=True` (or `allow_existing=True` when checking an existing repo file).
    """
    repo = Path(repo_root).resolve()
    target_path = (repo / rel_path).resolve()
    if not target_path.is_relative_to(repo / "lean" / "PEqualBQP" / "Outside"):
        raise ValueError(f"reduction path must sit under lean/PEqualBQP/Outside/: {rel_path}")

    env_sha = frozen.environment(repo)
    raw_bytes = lean_source.encode("utf-8")
    file_sha = hashlib.sha256(raw_bytes).hexdigest()

    lock_path = _repo_lock_path(repo)
    with lock_path.open("a+", encoding="utf-8") as lock_fh:
        fcntl.flock(lock_fh.fileno(), fcntl.LOCK_EX)
        created_transient = False
        try:
            if os.path.lexists(target_path):
                if not allow_existing:
                    raise FileExistsError(
                        f"refusing to overwrite existing reduction file {rel_path}; pick a free slot"
                    )
                existing_bytes = target_path.read_bytes()
                if existing_bytes != raw_bytes:
                    raise FileExistsError(
                        f"existing file {rel_path} bytes differ from candidate source"
                    )
            else:
                target_path.parent.mkdir(parents=True, exist_ok=True)
                target_path.write_bytes(raw_bytes)
                created_transient = True

            guard_ok, guard_err = run_file_guard(repo, target_path, unit.imports)
            if not guard_ok:
                return KernelVerdict(
                    accepted=False,
                    exit_code=1,
                    status_line=f"REJECTED (file-guard): {guard_err}",
                    file_sha256=file_sha,
                    environment_sha256=env_sha,
                    children=(),
                    manifest={},
                    guard_ok=False,
                    guard_error=guard_err,
                    stdout="",
                    stderr=guard_err,
                )

            with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8", delete=False) as tf:
                tf.write(unit.statement + "\n")
                stmt_path = Path(tf.name)
            try:
                cmd = ["node", str(repo / "tools" / "check-lean.mjs"), str(target_path), str(stmt_path), "reduce"]
                rc, proc_out, proc_err, timed_out = _run_checker_subprocess(
                    cmd, cwd=repo, env=_tool_env(), timeout_s=checker_timeout_s
                )
            finally:
                stmt_path.unlink(missing_ok=True)

            if timed_out:
                return KernelVerdict(
                    accepted=False,
                    exit_code=124,
                    status_line=f"REJECTED (timeout): check-lean.mjs exceeded {checker_timeout_s:.0f}s",
                    file_sha256=file_sha,
                    environment_sha256=env_sha,
                    children=(),
                    manifest={},
                    guard_ok=True,
                    stdout=proc_out,
                    stderr=proc_err,
                )

            if rc != 0:
                combined = (proc_out + "\n" + proc_err).strip()
                last_line = [ln for ln in combined.splitlines() if ln.strip()][-1] if combined else f"exit {rc}"
                return KernelVerdict(
                    accepted=False,
                    exit_code=rc,
                    status_line=last_line,
                    file_sha256=file_sha,
                    environment_sha256=env_sha,
                    children=(),
                    manifest={},
                    guard_ok=True,
                    stdout=proc_out,
                    stderr=proc_err,
                )

            ok, status_line, kids, manifest = parse_check_lean_output(
                proc_out,
                parent_statement=unit.statement,
                imports=unit.imports,
                environment_sha256=env_sha,
                practice_only=unit.practice_only,
                max_child_chars=max_child_chars,
            )
            if ok and check_nontrivial and kids:
                ran, trivial_idxs, probe_diag = probe_trivial_children(
                    repo,
                    [c.statement for c in kids],
                    imports=unit.imports,
                )
                if ran and trivial_idxs:
                    ok = False
                    status_line = (
                        f"REJECTED (trivial-child): {probe_diag}; "
                        "every child must be a genuinely hard, non-trivial problem"
                    )
            return KernelVerdict(
                accepted=ok,
                exit_code=0 if ok else 1,
                status_line=status_line,
                file_sha256=file_sha,
                environment_sha256=env_sha,
                children=kids,
                manifest=manifest,
                guard_ok=True,
                stdout=proc_out,
                stderr=proc_err,
            )
        finally:
            if created_transient and not keep_file:
                target_path.unlink(missing_ok=True)
                _cleanup_transient_build_outputs(repo, module)
            fcntl.flock(lock_fh.fileno(), fcntl.LOCK_UN)
