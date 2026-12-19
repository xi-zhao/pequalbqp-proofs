#!/usr/bin/env python3
"""Unified pbqp-verdict/1 entrypoint wrapping file-guard.py and check-lean.mjs.

Usage:
    python3 tools/checker_entry.py <proof.lean> <statement.txt> [check|refute|reduce] [--repo-root <dir>]

Exit codes:
    0: accepted
    1: rejected
    3: fault
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
from types import ModuleType

SCHEMA_VERSION = "pbqp-verdict/1"
VALID_KINDS = ("check", "refute", "reduce")
TIMEOUT_BY_KIND = {
    "check": 1800,
    "refute": 1800,
    "reduce": 3600,
}

CANONICAL_REJECTION_CLASSES = frozenset(
    {
        "timeout",
        "too-big",
        "no-theorem",
        "statement",
        "sorry",
        "axiom",
        "kernel",
        "guard",
        "reduce-child",
        "reduce-waste",
        "not-a-project-module",
    }
)

_REJECTED_RE = re.compile(r"^REJECTED \(([^)]+)\):\s*(.*)$")
_ACCEPTED_RE = re.compile(r"^ACCEPTED \((check|refute|reduce)\):\s*(.*)$")
_CHILD_RE = re.compile(r"^CHILD (\d+) (.*)$")
_CHILDREN_RE = re.compile(r"^CHILDREN (\d+)$")
_FAULT_RE = re.compile(r"^CHECKER (?:FAULT|MEMORY):\s*(.*)$")
_TOP_THEOREM_MOD_RE = re.compile(
    r"^theorem ((?:PEqualBQP\.Outside|CheckerSuite)\.[A-Za-z][A-Za-z0-9_]*)(?![A-Za-z0-9_'!?.])",
    re.M,
)

_REJECTION_CLASS_MAP = {
    "timeout": "timeout",
    "too-big": "too-big",
    "no-theorem": "no-theorem",
    "statement": "statement",
    "reduce-conclusion": "statement",
    "sorry": "sorry",
    "axiom": "axiom",
    "kernel": "kernel",
    "does-not-compile": "kernel",
    "defs-root": "kernel",
    "redeclares": "kernel",
    "reserved-name": "kernel",
    "guard": "guard",
    "reduce-child": "reduce-child",
    "reduce-shape": "reduce-child",
    "reduce-extra": "reduce-child",
    "reduce-waste": "reduce-waste",
    "not-a-project-module": "not-a-project-module",
}

_FIX_BY_CLASS = {
    "timeout": "Simplify heavy tactics, avoid large simp/decide searches, or split the goal into smaller subgoals with reduce.",
    "too-big": "Reduce proof file size to at most 524288 bytes (512 KiB) by removing redundant helpers or verbose proof terms.",
    "no-theorem": "Declare a top-level theorem matching the module's exact full name (e.g., theorem PEqualBQP.Outside.<Name> : ...).",
    "statement": "Match the theorem type to the recorded statement exactly (or its negation for refute, or T1 -> ... -> Tk -> S for reduce) using only Mathlib and PEqualBQP.Defs.",
    "sorry": "Remove all occurrences of sorry and close every goal with valid Lean tactics.",
    "axiom": "Remove custom axioms and tactics such as native_decide; use only propext, Classical.choice, and Quot.sound.",
    "kernel": "Fix Lean compilation/type errors and ensure declarations do not redeclare or alter Mathlib or PEqualBQP.Defs symbols.",
    "guard": "Satisfy plain-file guard rules: use only allowed imports (Mathlib, QuantumInfo, PEqualBQP.Defs), avoid forbidden syntax/metaprogramming/strings, and keep helpers inside the file's own namespace.",
    "reduce-child": "Ensure the reduction declares only the theorem with 2..4 distinct non-dependent closed Prop premises in the statement environment, under 2000 characters each, with no text/meta types or mdata nodes.",
    "reduce-waste": "Replace any child premise that contains the target statement as a subterm or evaluates to false under decide with a non-trivial subgoal.",
    "not-a-project-module": "Place the proof file under lean/PEqualBQP/Outside/ (or lean/CheckerSuite/) using a valid Lean module filename.",
}

_GUARD_SUBCODE_FIX = {
    "too-big": _FIX_BY_CLASS["too-big"],
    "sorry": _FIX_BY_CLASS["sorry"],
    "axiom": _FIX_BY_CLASS["axiom"],
    "no-theorem": _FIX_BY_CLASS["no-theorem"],
    "not-a-project-module": _FIX_BY_CLASS["not-a-project-module"],
    "guard": _FIX_BY_CLASS["guard"],
}


def _load_file_guard(tools_dir: Path | None = None) -> ModuleType:
    guard_path = (tools_dir or Path(__file__).resolve().parent) / "file-guard.py"
    spec = importlib.util.spec_from_file_location("pequalbqp_file_guard", guard_path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"unable to load file-guard.py from {guard_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _compute_fingerprint(
    *,
    verdict: str,
    kind: str,
    proof_sha256: str,
    statement_sha256: str,
    reason_code: str | None,
    manifest: dict | None,
    children: list[str],
) -> str:
    canonical = {
        "schema": SCHEMA_VERSION,
        "verdict": verdict,
        "kind": kind,
        "proof_sha256": proof_sha256,
        "statement_sha256": statement_sha256,
        "reason_code": reason_code,
        "manifest": manifest,
        "children": children,
    }
    encoded = json.dumps(canonical, separators=(",", ":"), sort_keys=True, ensure_ascii=False).encode("utf-8")
    return _sha256_hex(encoded)


def build_verdict(
    *,
    verdict: str,
    kind: str,
    proof_sha256: str,
    statement_sha256: str,
    reason_code: str | None,
    manifest: dict | None,
    children: list[str],
    fact: str,
    fix: str,
) -> dict:
    return {
        "schema": SCHEMA_VERSION,
        "verdict": verdict,
        "kind": kind,
        "proof_sha256": proof_sha256,
        "statement_sha256": statement_sha256,
        "fingerprint": _compute_fingerprint(
            verdict=verdict,
            kind=kind,
            proof_sha256=proof_sha256,
            statement_sha256=statement_sha256,
            reason_code=reason_code,
            manifest=manifest,
            children=children,
        ),
        "reason_code": reason_code,
        "manifest": manifest,
        "children": children,
        "fact": fact,
        "fix": fix,
    }


def map_rejection_class(raw_cls: str) -> str:
    cls = (raw_cls or "").strip()
    if cls in _REJECTION_CLASS_MAP:
        return _REJECTION_CLASS_MAP[cls]
    if cls.startswith("reduce-"):
        return "reduce-child"
    return "kernel"


def _is_dir_writable(path: Path) -> bool:
    if not path.is_dir():
        return False
    try:
        fd, probe = tempfile.mkstemp(prefix=".pbqp-probe-", dir=str(path))
        os.close(fd)
        os.unlink(probe)
        return True
    except OSError:
        return False


def _choose_staged_rel(proof_path: Path, proof_text: str, target_lean: Path, file_guard: ModuleType) -> Path:
    try:
        rel = proof_path.resolve().relative_to(target_lean.resolve())
        parts = rel.parts
        if (
            len(parts) >= 2
            and parts[0] in ("PEqualBQP", "CheckerSuite")
            and rel.suffix == ".lean"
            and all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(\.lean)?", p) for p in parts)
        ):
            return rel
    except (ValueError, OSError):
        pass

    stripped, _ = file_guard.strip_comments(proof_text, keep_pbqp_claims=False, fail_unterminated=False)
    m = _TOP_THEOREM_MOD_RE.search(stripped)
    if m:
        mod_parts = m.group(1).split(".")
        return Path(*mod_parts[:-1], mod_parts[-1] + ".lean")

    stem = proof_path.stem
    if proof_path.suffix == ".lean" and stem != "proof" and re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", stem):
        return Path("PEqualBQP", "Outside", proof_path.name)
    return Path("PEqualBQP", "Outside", "Proof.lean")


def _prepare_tmp_staging(
    stage_base: Path,
    target_root: Path,
    proof_path: Path,
    proof_bytes: bytes,
    proof_text: str,
    file_guard: ModuleType,
) -> tuple[Path, Path, Path]:
    """Copy minimal project layout into /tmp so check-lean.mjs never writes to a read-only tree."""
    stage_root = stage_base / "repo"
    stage_home = stage_base / "home"
    stage_home.mkdir(parents=True, exist_ok=True)
    src_lean = target_root / "lean"
    dst_lean = stage_root / "lean"
    dst_lean.mkdir(parents=True, exist_ok=True)

    git_src = target_root / ".git"
    if git_src.exists():
        (stage_root / ".git").symlink_to(git_src)

    for cfg in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        src_cfg = src_lean / cfg
        if src_cfg.is_file():
            dst_cfg = dst_lean / cfg
            shutil.copy2(src_cfg, dst_cfg)
            os.chmod(dst_cfg, 0o644)

    for top_lean in ("CheckLemma.lean", "PEqualBQP.lean", "CheckerSuite.lean"):
        src_f = src_lean / top_lean
        if src_f.is_file():
            shutil.copy2(src_f, dst_lean / top_lean)

    pkg_dir = dst_lean / "PEqualBQP"
    pkg_dir.mkdir(parents=True, exist_ok=True)
    defs_lean = src_lean / "PEqualBQP" / "Defs.lean"
    if defs_lean.is_file():
        shutil.copy2(defs_lean, pkg_dir / "Defs.lean")
    for sub in ("Defs", "Library"):
        src_sub = src_lean / "PEqualBQP" / sub
        if src_sub.is_dir():
            shutil.copytree(src_sub, pkg_dir / sub, copy_function=shutil.copy2)

    src_lake = src_lean / ".lake"
    dst_lake = dst_lean / ".lake"
    dst_lake.mkdir(parents=True, exist_ok=True)
    if (src_lake / "packages").exists():
        (dst_lake / "packages").symlink_to(src_lake / "packages", target_is_directory=True)

    src_build = src_lake / "build"
    if src_build.is_dir():
        def _ignore_outside(directory: str, names: list[str]) -> set[str]:
            p = Path(directory)
            if p.name == "PEqualBQP" and p.parent.name in ("lean", "ir"):
                return {"Outside"} & set(names)
            return set()

        shutil.copytree(src_build, dst_lake / "build", ignore=_ignore_outside, copy_function=shutil.copy2)

    rel_proof = _choose_staged_rel(proof_path, proof_text, src_lean, file_guard)
    staged_proof = dst_lean / rel_proof
    staged_proof.parent.mkdir(parents=True, exist_ok=True)
    staged_proof.write_bytes(proof_bytes)
    os.chmod(staged_proof, 0o644)
    return stage_root, stage_home, staged_proof


def _kill_process_group(proc: subprocess.Popen[bytes]) -> None:
    try:
        pgid = os.getpgid(proc.pid)
    except OSError:
        pgid = None
    if pgid is not None:
        try:
            os.killpg(pgid, signal.SIGTERM)
        except OSError:
            pass
    else:
        try:
            proc.terminate()
        except OSError:
            pass
    try:
        proc.wait(timeout=0.5)
        return
    except subprocess.TimeoutExpired:
        pass
    if pgid is not None:
        try:
            os.killpg(pgid, signal.SIGKILL)
        except OSError:
            pass
    else:
        try:
            proc.kill()
        except OSError:
            pass
    try:
        proc.wait(timeout=2.0)
    except subprocess.TimeoutExpired:
        pass


def _run_bounded(cmd: list[str], *, cwd: Path, env: dict[str, str], timeout_s: float) -> tuple[int, str, str, bool]:
    proc = subprocess.Popen(
        cmd,
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        start_new_session=True,
    )
    try:
        out_b, err_b = proc.communicate(timeout=timeout_s)
        return proc.returncode, out_b.decode("utf-8", errors="replace"), err_b.decode("utf-8", errors="replace"), False
    except subprocess.TimeoutExpired:
        _kill_process_group(proc)
        try:
            out_b, err_b = proc.communicate(timeout=1.0)
        except Exception:
            out_b, err_b = b"", b""
        return -1, out_b.decode("utf-8", errors="replace"), err_b.decode("utf-8", errors="replace"), True


_LAKE_BOILERPLATE_RE = re.compile(
    r"^(?:"
    r"Some required targets logged failures:\s*$"
    r"|-\s+(?:PEqualBQP|CheckerSuite)(?:\.[A-Za-z0-9_]+)*\s*$"
    r"|error:\s*build failed\s*$"
    r"|error:\s*Lean exited with code \d+\s*$"
    r"|(?:[✔✖⚠ℹ]\s+|info:\s+)?\[\d+/\d+\]\s+(?:Built|Building|Replayed|Running)\b.*"
    r")$",
    re.I,
)
_LEAN_LOC_RE = re.compile(r"\S+\.lean:\d+:\d+:")
_LEAN_WARNING_RE = re.compile(r"^(?:warning:|info:|trace:|\S+\.lean:\d+:\d+:\s*(?:warning|info):)", re.I)
_LEAN_ERROR_HEADER_RE = re.compile(
    r"^(?:error:\s+\S+\.lean:\d+:\d+:|\S+\.lean:\d+:\d+:\s*error:|error:\s+)",
    re.I,
)
_DIAG_BOUNDARY_RE = re.compile(
    r"^(?:error:|warning:|info:|trace:|\S+\.lean:\d+:\d+:)",
    re.I,
)


def _extract_compile_diagnostics(detail_lines: list[str], *, max_chars: int = 800) -> str:
    """Extract meaningful Lean compiler error lines, stripping Lake summary boilerplate."""
    cleaned: list[str] = []
    for raw in detail_lines:
        stripped = raw.strip()
        if not stripped:
            continue
        if _LAKE_BOILERPLATE_RE.match(stripped):
            continue
        cleaned.append(stripped)

    if not cleaned:
        cleaned = [line.strip() for line in detail_lines if line.strip()]
    if not cleaned:
        return ""

    # Group Lean error headers with their indented/follow-up diagnostic context lines
    # (e.g., expected/actual types under "type mismatch").
    loc_error_blocks: list[list[str]] = []
    generic_error_blocks: list[list[str]] = []
    current_block: list[str] | None = None
    current_has_loc = False

    def _flush() -> None:
        nonlocal current_block, current_has_loc
        if current_block:
            if current_has_loc:
                loc_error_blocks.append(current_block)
            else:
                generic_error_blocks.append(current_block)
        current_block = None
        current_has_loc = False

    for line in cleaned:
        if _LEAN_ERROR_HEADER_RE.match(line) and not _LEAN_WARNING_RE.match(line):
            _flush()
            current_block = [line]
            current_has_loc = bool(_LEAN_LOC_RE.search(line))
        elif _DIAG_BOUNDARY_RE.match(line):
            _flush()
        elif current_block is not None:
            current_block.append(line)
    _flush()

    selected: list[str] = []
    if loc_error_blocks or generic_error_blocks:
        for block in loc_error_blocks + generic_error_blocks:
            selected.extend(block)
    else:
        loc_lines = [l for l in cleaned if _LEAN_LOC_RE.search(l) and not _LEAN_WARNING_RE.match(l)]
        if loc_lines:
            selected = loc_lines
        else:
            non_warn = [l for l in cleaned if not _LEAN_WARNING_RE.match(l)]
            selected = non_warn if non_warn else cleaned

    joined = " | ".join(selected)
    if len(joined) > max_chars:
        joined = joined[: max_chars - 3] + "..."
    return joined


def _parse_check_lean_output(kind: str, rc: int, stdout_text: str, stderr_text: str) -> tuple[str, str | None, dict | None, list[str], str, str]:
    out_lines = [line.rstrip("\r") for line in stdout_text.splitlines() if line]
    err_lines = [line.rstrip("\r") for line in stderr_text.splitlines() if line]

    manifest: dict | None = None
    manifest_error: str | None = None
    for line in out_lines:
        if line.startswith("MANIFEST "):
            try:
                parsed = json.loads(line[len("MANIFEST "):])
                if isinstance(parsed, dict) and isinstance(parsed.get("rests_on"), list) and isinstance(parsed.get("defs"), list):
                    manifest = parsed
                else:
                    manifest_error = "MANIFEST JSON is missing required rests_on/defs lists."
            except ValueError as exc:
                manifest_error = f"Malformed MANIFEST JSON: {exc}"

    declared_children: int | None = None
    children_pairs: list[tuple[int, str]] = []
    for line in out_lines:
        m_cnt = _CHILDREN_RE.match(line)
        if m_cnt:
            declared_children = int(m_cnt.group(1))
            continue
        m_ch = _CHILD_RE.match(line)
        if m_ch:
            children_pairs.append((int(m_ch.group(1)), m_ch.group(2)))

    if rc == 0:
        acc_line = next((line for line in reversed(out_lines) if _ACCEPTED_RE.match(line)), None)
        if acc_line is None:
            return (
                "fault",
                None,
                None,
                [],
                "check-lean.mjs exited 0 without an ACCEPTED verdict line.",
                "Inspect check-lean.mjs and CheckLemma output for truncation or wrapper mismatch.",
            )
        m_acc = _ACCEPTED_RE.match(acc_line)
        assert m_acc is not None
        if m_acc.group(1) != kind:
            return (
                "fault",
                None,
                None,
                [],
                f"check-lean.mjs accepted mode {m_acc.group(1)} when {kind} was requested.",
                "Verify checker CLI arguments and check-lean.mjs invocation.",
            )
        if manifest_error is not None or manifest is None:
            return (
                "fault",
                None,
                None,
                [],
                manifest_error or "check-lean.mjs exited 0 without a MANIFEST line.",
                "Ensure check-lean.mjs emits a complete MANIFEST JSON line before ACCEPTED.",
            )

        children: list[str] = []
        if kind == "reduce":
            if not children_pairs:
                return (
                    "fault",
                    None,
                    None,
                    [],
                    "check-lean.mjs accepted reduce without emitting any CHILD lines.",
                    "Inspect CheckLemma reduce output for CHILD lines.",
                )
            indices = [idx for idx, _ in children_pairs]
            expected_0 = list(range(len(children_pairs)))
            expected_1 = list(range(1, len(children_pairs) + 1))
            if indices not in (expected_0, expected_1):
                return (
                    "fault",
                    None,
                    None,
                    [],
                    f"Malformed or out-of-order CHILD indices in reduce output: {indices}.",
                    "Inspect CheckLemma CHILD line ordering.",
                )
            if declared_children is not None and declared_children != len(children_pairs):
                return (
                    "fault",
                    None,
                    None,
                    [],
                    f"CHILDREN count ({declared_children}) does not match parsed CHILD lines ({len(children_pairs)}).",
                    "Inspect CheckLemma CHILDREN/CHILD framing.",
                )
            children = [text for _, text in children_pairs]
        elif children_pairs:
            return (
                "fault",
                None,
                None,
                [],
                f"Unexpected CHILD lines emitted for kind={kind}.",
                "Verify check-lean.mjs kind parameter.",
            )

        return (
            "accepted",
            None,
            manifest,
            children,
            m_acc.group(2) or acc_line,
            "",
        )

    for line in reversed(out_lines + err_lines):
        m_rej = _REJECTED_RE.match(line)
        if m_rej:
            raw_cls, msg = m_rej.group(1), m_rej.group(2)
            canon = map_rejection_class(raw_cls)
            detail_lines = [l for l in out_lines if l != line and not l.startswith("MANIFEST ")]
            fact = msg.strip() or f"Rejected with class {raw_cls}."
            if raw_cls == "does-not-compile":
                diag_source = detail_lines
                if not diag_source:
                    diag_source = [
                        l for l in err_lines
                        if l != line and not l.startswith("checker stage:")
                    ]
                tail_err = _extract_compile_diagnostics(diag_source, max_chars=800)
                if tail_err:
                    fact = f"{fact} ({tail_err})"
            return (
                "rejected",
                canon,
                None,
                [],
                fact,
                _FIX_BY_CLASS[canon],
            )

    for line in reversed(err_lines + out_lines):
        m_fault = _FAULT_RE.match(line)
        if m_fault:
            return (
                "fault",
                None,
                None,
                [],
                m_fault.group(1).strip() or line,
                "Inspect checker runtime dependencies (Node, Lean toolchain, Mathlib cache, Git config, memory limit) and retry.",
            )

    tail = (err_lines or out_lines)[-3:]
    summary = " | ".join(tail) if tail else f"check-lean.mjs exited with status {rc} without a verdict."
    return (
        "fault",
        None,
        None,
        [],
        summary,
        "Inspect checker runtime dependencies (Node, Lean toolchain, Mathlib cache, Git config, memory limit) and retry.",
    )


def _parse_cli_args(argv: list[str]) -> tuple[str, str, str, str | None]:
    positional: list[str] = []
    repo_root: str | None = None
    i = 0
    while i < len(argv):
        arg = argv[i]
        if arg == "--repo-root":
            if i + 1 >= len(argv):
                raise ValueError("--repo-root requires a directory argument")
            repo_root = argv[i + 1]
            i += 2
            continue
        if arg.startswith("--repo-root="):
            repo_root = arg.split("=", 1)[1]
            if not repo_root:
                raise ValueError("--repo-root requires a non-empty directory argument")
            i += 1
            continue
        if arg.startswith("-"):
            raise ValueError(f"unknown option: {arg}")
        positional.append(arg)
        i += 1

    if len(positional) < 2 or len(positional) > 3:
        raise ValueError("usage: python3 tools/checker_entry.py <proof.lean> <statement.txt> [check|refute|reduce] [--repo-root <dir>]")
    proof_arg = positional[0]
    stmt_arg = positional[1]
    kind = positional[2] if len(positional) == 3 else "check"
    if kind not in VALID_KINDS:
        raise ValueError(f"kind must be check, refute, or reduce, got {kind!r}")
    return proof_arg, stmt_arg, kind, repo_root


def run_check(
    proof_file: str | Path,
    statement_file: str | Path,
    kind: str = "check",
    *,
    repo_root: str | Path | None = None,
    checker_root: Path | None = None,
    check_lean_script: Path | None = None,
    timeout_s: float | None = None,
) -> tuple[dict, int]:
    """Run file-guard preflight and check-lean.mjs, returning (verdict_dict, exit_code)."""
    if kind not in VALID_KINDS:
        v = build_verdict(
            verdict="fault",
            kind="check",
            proof_sha256="",
            statement_sha256="",
            reason_code=None,
            manifest=None,
            children=[],
            fact=f"Invalid check kind {kind!r}; expected one of check, refute, reduce.",
            fix="Pass check, refute, or reduce as the third positional argument.",
        )
        return v, 3

    proof_path = Path(proof_file)
    stmt_path = Path(statement_file)

    proof_bytes: bytes | None = None
    proof_err: str | None = None
    try:
        if not proof_path.is_file():
            raise FileNotFoundError(f"proof file not found: {proof_path}")
        proof_bytes = proof_path.read_bytes()
    except OSError as exc:
        proof_err = f"Unable to read proof file {proof_path}: {exc}"
    proof_sha256 = _sha256_hex(proof_bytes) if proof_bytes is not None else ""

    stmt_bytes: bytes | None = None
    stmt_err: str | None = None
    try:
        if not stmt_path.is_file():
            raise FileNotFoundError(f"statement file not found: {stmt_path}")
        stmt_bytes = stmt_path.read_bytes()
    except OSError as exc:
        stmt_err = f"Unable to read statement file {stmt_path}: {exc}"
    statement_sha256 = _sha256_hex(stmt_bytes) if stmt_bytes is not None else ""

    if proof_err is not None or proof_bytes is None:
        v = build_verdict(
            verdict="fault",
            kind=kind,
            proof_sha256=proof_sha256,
            statement_sha256=statement_sha256,
            reason_code=None,
            manifest=None,
            children=[],
            fact=proof_err or f"Unable to read proof file {proof_path}.",
            fix="Verify the proof file path exists and is readable.",
        )
        return v, 3

    if stmt_err is not None or stmt_bytes is None:
        v = build_verdict(
            verdict="fault",
            kind=kind,
            proof_sha256=proof_sha256,
            statement_sha256=statement_sha256,
            reason_code=None,
            manifest=None,
            children=[],
            fact=stmt_err or f"Unable to read statement file {stmt_path}.",
            fix="Verify the statement file path exists and is readable.",
        )
        return v, 3

    base_checker_root = checker_root or Path(__file__).resolve().parents[1]
    tools_dir = base_checker_root / "tools"
    try:
        file_guard = _load_file_guard(tools_dir)
    except Exception as exc:
        v = build_verdict(
            verdict="fault",
            kind=kind,
            proof_sha256=proof_sha256,
            statement_sha256=statement_sha256,
            reason_code=None,
            manifest=None,
            children=[],
            fact=f"Failed to load file-guard.py: {exc}",
            fix="Verify tools/file-guard.py is present and intact.",
        )
        return v, 3

    max_bytes = getattr(file_guard, "MAX_FILE_BYTES", 512 * 1024)
    if len(proof_bytes) > max_bytes:
        v = build_verdict(
            verdict="rejected",
            kind=kind,
            proof_sha256=proof_sha256,
            statement_sha256=statement_sha256,
            reason_code="too-big",
            manifest=None,
            children=[],
            fact=f"Proof file size {len(proof_bytes)} bytes exceeds 512 KiB limit ({max_bytes} bytes).",
            fix=_FIX_BY_CLASS["too-big"],
        )
        return v, 1

    try:
        proof_text = proof_bytes.decode("utf-8")
    except UnicodeDecodeError:
        v = build_verdict(
            verdict="rejected",
            kind=kind,
            proof_sha256=proof_sha256,
            statement_sha256=statement_sha256,
            reason_code="guard",
            manifest=None,
            children=[],
            fact="Proof file is not valid UTF-8 text.",
            fix="Save the proof file as UTF-8 plain text.",
        )
        return v, 1

    allowed_env = os.environ.get("PEQUALBQP_ALLOWED_IMPORTS", "").strip()
    allowed_imports = allowed_env.split() if allowed_env else None
    guard_ok, guard_reason = file_guard.check_source(
        proof_text,
        str(proof_path),
        allowed_imports=allowed_imports,
    )
    if not guard_ok:
        sub_code = file_guard.guard_code(guard_reason)
        reason_code = "too-big" if sub_code == "too-big" else "guard"
        v = build_verdict(
            verdict="rejected",
            kind=kind,
            proof_sha256=proof_sha256,
            statement_sha256=statement_sha256,
            reason_code=reason_code,
            manifest=None,
            children=[],
            fact=f"Plain-file guard rejected proof ({sub_code}): {guard_reason}",
            fix=_GUARD_SUBCODE_FIX.get(sub_code, _FIX_BY_CLASS["guard"]),
        )
        return v, 1

    script_path = check_lean_script or (tools_dir / "check-lean.mjs")
    if not script_path.is_file():
        v = build_verdict(
            verdict="fault",
            kind=kind,
            proof_sha256=proof_sha256,
            statement_sha256=statement_sha256,
            reason_code=None,
            manifest=None,
            children=[],
            fact=f"Missing check-lean script at {script_path}.",
            fix="Verify tools/check-lean.mjs is installed in the checker tree.",
        )
        return v, 3

    effective_repo = repo_root if repo_root is not None else os.environ.get("PEQUALBQP_REPO_ROOT")
    target_root = Path(effective_repo).resolve() if effective_repo else base_checker_root
    target_lean = target_root / "lean"
    if not target_lean.is_dir():
        v = build_verdict(
            verdict="fault",
            kind=kind,
            proof_sha256=proof_sha256,
            statement_sha256=statement_sha256,
            reason_code=None,
            manifest=None,
            children=[],
            fact=f"Missing lean/ directory in repository root {target_root}.",
            fix="Pass a valid --repo-root containing lean/.",
        )
        return v, 3

    effective_timeout = float(TIMEOUT_BY_KIND[kind] if timeout_s is None else timeout_s)
    env = dict(os.environ)
    if repo_root is not None:
        env["PEQUALBQP_REPO_ROOT"] = str(target_root)

    needs_staging = os.environ.get("PEQUALBQP_STAGE_TMP") == "1" or not _is_dir_writable(target_lean)
    if needs_staging:
        with tempfile.TemporaryDirectory(prefix="pbqp-stage-") as stage_tmp:
            stage_root, stage_home, staged_proof = _prepare_tmp_staging(
                Path(stage_tmp),
                target_root,
                proof_path,
                proof_bytes,
                proof_text,
                file_guard,
            )
            env["PEQUALBQP_REPO_ROOT"] = str(stage_root)
            env["HOME"] = str(stage_home)
            env["PEQUALBQP_HOME"] = str(stage_home)
            env.setdefault("GIT_CONFIG_COUNT", "1")
            env.setdefault("GIT_CONFIG_KEY_0", "safe.directory")
            env.setdefault("GIT_CONFIG_VALUE_0", "*")
            cmd = ["node", str(script_path), str(staged_proof), str(stmt_path), kind]
            try:
                rc, stdout_text, stderr_text, timed_out = _run_bounded(
                    cmd,
                    cwd=stage_root,
                    env=env,
                    timeout_s=effective_timeout,
                )
            except OSError as exc:
                v = build_verdict(
                    verdict="fault",
                    kind=kind,
                    proof_sha256=proof_sha256,
                    statement_sha256=statement_sha256,
                    reason_code=None,
                    manifest=None,
                    children=[],
                    fact=f"Failed to invoke node check-lean.mjs: {exc}",
                    fix="Verify Node.js 20+ is installed and on PATH.",
                )
                return v, 3
    else:
        cmd = ["node", str(script_path), str(proof_path), str(stmt_path), kind]
        try:
            rc, stdout_text, stderr_text, timed_out = _run_bounded(
                cmd,
                cwd=base_checker_root,
                env=env,
                timeout_s=effective_timeout,
            )
        except OSError as exc:
            v = build_verdict(
                verdict="fault",
                kind=kind,
                proof_sha256=proof_sha256,
                statement_sha256=statement_sha256,
                reason_code=None,
                manifest=None,
                children=[],
                fact=f"Failed to invoke node check-lean.mjs: {exc}",
                fix="Verify Node.js 20+ is installed and on PATH.",
            )
            return v, 3

    if timed_out:
        v = build_verdict(
            verdict="rejected",
            kind=kind,
            proof_sha256=proof_sha256,
            statement_sha256=statement_sha256,
            reason_code="timeout",
            manifest=None,
            children=[],
            fact=f"Verification timed out after {int(effective_timeout)}s in {kind} mode.",
            fix=_FIX_BY_CLASS["timeout"],
        )
        return v, 1

    verdict, reason_code, manifest, children, fact, fix = _parse_check_lean_output(
        kind, rc, stdout_text, stderr_text
    )
    exit_code = 0 if verdict == "accepted" else (1 if verdict == "rejected" else 3)
    v = build_verdict(
        verdict=verdict,
        kind=kind,
        proof_sha256=proof_sha256,
        statement_sha256=statement_sha256,
        reason_code=reason_code,
        manifest=manifest,
        children=children,
        fact=fact,
        fix=fix,
    )
    return v, exit_code


def main(argv: list[str] | None = None) -> int:
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    try:
        proof_arg, stmt_arg, kind, repo_root = _parse_cli_args(raw_argv)
    except ValueError as exc:
        v = build_verdict(
            verdict="fault",
            kind="check",
            proof_sha256="",
            statement_sha256="",
            reason_code=None,
            manifest=None,
            children=[],
            fact=str(exc),
            fix="Usage: python3 tools/checker_entry.py <proof.lean> <statement.txt> [check|refute|reduce] [--repo-root <dir>]",
        )
        sys.stdout.write(json.dumps(v, ensure_ascii=False, separators=(",", ":")) + "\n")
        sys.stdout.flush()
        return 3

    verdict_obj, code = run_check(proof_arg, stmt_arg, kind, repo_root=repo_root)
    sys.stdout.write(json.dumps(verdict_obj, ensure_ascii=False, separators=(",", ":")) + "\n")
    sys.stdout.flush()
    return code


if __name__ == "__main__":
    sys.exit(main())
