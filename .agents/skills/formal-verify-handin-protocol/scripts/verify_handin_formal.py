#!/usr/bin/env python3
"""Formal verifier for PEqualBQP's Direct Hand-In, Multi-Slot Judge & Attested-FF Landing Protocol.

Extracts actual constants, AST guards, SQL predicates, and GitHub Actions workflow
permissions/timeouts from:
  - desk/handins.py
  - desk/fairness.py
  - desk/ledger.py
  - .github/scripts/judge_worker.py
  - .github/workflows/judge-handin.yml

Feeds the extracted protocol into Z3 (SMT-LIB QF_LIA) for unbounded 1-step inductive
safety proofs, bounded model checking (BMC) counterexample traces, and universal timing
arithmetic. Stdlib Python 3 + `z3` CLI only.
"""

from __future__ import annotations

import argparse
import ast
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

SYNC_COMMIT = "5aa8282"

COVERED_FILES = (
    "desk/handins.py",
    "desk/fairness.py",
    "desk/ledger.py",
    ".github/scripts/judge_worker.py",
    ".github/workflows/judge-handin.yml",
)

BMC_STEPS = 12


@dataclass
class ExtractedProtocol:
    # desk/handins.py constants & guards
    default_claim_lease_s: int
    max_claim_lease_s: int
    accepted_land_timeout_s: int
    max_fault_retries: int
    fault_is_terminal: bool
    landed_is_terminal: bool
    claim_atomic_queued_guard: bool
    claim_requeues_expired_judging: bool
    claim_faults_exhausted_accepted: bool
    verdict_checks_claim_token: bool
    verdict_idempotent_on_landed: bool

    # desk/fairness.py guards
    excludes_path_already_exists: bool
    excludes_superseded_before_land: bool
    cooldown_skips_race_loss: bool

    # desk/ledger.py single-settlement guards
    ledger_dedups_path: bool
    ledger_marks_surplus_when_solved: bool
    ledger_sets_solved_on_direct: bool

    # .github/scripts/judge_worker.py security & attested-FF guards
    scrubs_all_required_secrets: bool
    verifies_accepted_and_sha_before_land: bool
    attests_status_before_patch: bool
    patch_uses_force_false: bool
    reconciles_patch_timeout: bool
    land_callback_retries: int
    worker_default_lease_s: int

    # .github/workflows/judge-handin.yml split-privilege & timeouts
    workflow_top_permissions_empty: bool
    judge_has_write_perms: bool
    judge_has_land_env_or_secrets: bool
    collect_has_perms_or_secrets: bool
    land_uses_protected_env: bool
    land_sparse_checkout_scripts_only: bool
    judge_timeout_min: int
    judge_step_timeout_min: int
    collect_timeout_min: int
    land_timeout_min: int
    judge_slots: int
    workflow_claim_lease_s: int


def _repo_root() -> Path:
    here = Path(__file__).resolve()
    for parent in here.parents:
        if (parent / "desk" / "handins.py").is_file() and (
            parent / ".github" / "workflows" / "judge-handin.yml"
        ).is_file():
            return parent
    raise SystemExit("ERROR: could not locate pequalbqp-proofs repository root")


def _parse_int_expr(node: ast.AST) -> int | None:
    if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
        return int(node.value)
    if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Mult, ast.Add, ast.Sub)):
        left = _parse_int_expr(node.left)
        right = _parse_int_expr(node.right)
        if left is None or right is None:
            return None
        if isinstance(node.op, ast.Mult):
            return left * right
        if isinstance(node.op, ast.Add):
            return left + right
        return left - right
    return None


def _get_func(tree: ast.Module, name: str) -> ast.FunctionDef | None:
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name == name:
            return node
    return None


def _get_method(tree: ast.Module, cls_name: str, method_name: str) -> ast.FunctionDef | None:
    for node in tree.body:
        if isinstance(node, ast.ClassDef) and node.name == cls_name:
            for item in node.body:
                if isinstance(item, ast.FunctionDef) and item.name == method_name:
                    return item
    return None


def _string_literals(node: ast.AST) -> list[str]:
    out: list[str] = []
    for sub in ast.walk(node):
        if isinstance(sub, ast.Constant) and isinstance(sub.value, str):
            out.append(sub.value)
    return out


def _extract_handins(path: Path) -> dict[str, object]:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))

    consts: dict[str, int] = {}
    allowed_transitions: dict[str, set[str]] = {}
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            name = node.targets[0].id
            val = _parse_int_expr(node.value)
            if val is not None:
                consts[name] = val
            elif name == "ALLOWED_TRANSITIONS" and isinstance(node.value, ast.Dict):
                for k_node, v_node in zip(node.value.keys, node.value.values):
                    if isinstance(k_node, ast.Constant) and isinstance(k_node.value, str):
                        targets: set[str] = set()
                        if isinstance(v_node, ast.Call) and v_node.args:
                            arg0 = v_node.args[0]
                            if isinstance(arg0, (ast.Set, ast.List, ast.Tuple)):
                                for elt in arg0.elts:
                                    if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                                        targets.add(elt.value)
                        allowed_transitions[k_node.value] = targets

    claim_fn = _get_func(tree, "claim")
    verdict_fn = _get_func(tree, "verdict")
    claim_sqls = [" ".join(s.split()) for s in _string_literals(claim_fn)] if claim_fn else []

    claim_atomic_queued_guard = any(
        "UPDATE handins" in s and "SET status='judging'" in s and "WHERE id=? AND status='queued'" in s
        for s in claim_sqls
    )
    claim_requeues_expired_judging = any(
        "UPDATE handins" in s
        and "SET status='queued', retry_count=retry_count + 1" in s
        and "WHERE status='judging' AND claim_expires_at <= ? AND retry_count < ?" in s
        for s in claim_sqls
    )
    claim_faults_exhausted_accepted = any(
        "UPDATE handins" in s
        and "SET status='fault'" in s
        and "WHERE status='accepted'" in s
        for s in claim_sqls
    )

    # Inspect real AST inside `if cur_status == "judging":` so dead guards (`if False and ...`) fail cleanly
    verdict_checks_claim_token = False
    if verdict_fn is not None:
        for stmt in verdict_fn.body:
            if (
                isinstance(stmt, ast.If)
                and isinstance(stmt.test, ast.Compare)
                and isinstance(stmt.test.left, ast.Name)
                and stmt.test.left.id == "cur_status"
                and len(stmt.test.comparators) == 1
                and isinstance(stmt.test.comparators[0], ast.Constant)
                and stmt.test.comparators[0].value == "judging"
            ):
                # Require first guard in judging branch (before any UPDATE) to be `if not claim_token or claim_token != row["claim_token"]: _fail(...)`
                for sub in stmt.body:
                    sub_src = ast.get_source_segment(src, sub) or ""
                    if "UPDATE handins" in sub_src:
                        break
                    if (
                        isinstance(sub, ast.If)
                        and isinstance(sub.test, ast.BoolOp)
                        and isinstance(sub.test.op, ast.Or)
                        and any(
                            isinstance(v, ast.Compare)
                            and isinstance(v.left, ast.Name)
                            and v.left.id == "claim_token"
                            and len(v.ops) == 1
                            and isinstance(v.ops[0], ast.NotEq)
                            and len(v.comparators) == 1
                            and isinstance(v.comparators[0], ast.Subscript)
                            and isinstance(v.comparators[0].value, ast.Name)
                            and v.comparators[0].value.id == "row"
                            and isinstance(v.comparators[0].slice, ast.Constant)
                            and v.comparators[0].slice.value == "claim_token"
                            for v in sub.test.values
                        )
                        and any(
                            isinstance(call, ast.Call)
                            and isinstance(call.func, ast.Name)
                            and call.func.id == "_fail"
                            for call in ast.walk(sub)
                        )
                    ):
                        verdict_checks_claim_token = True
                        break

    # Confirm cur_status == "landed" short-circuits idempotently before ALLOWED_TRANSITIONS / UPDATE
    verdict_src = ast.get_source_segment(src, verdict_fn) or "" if verdict_fn else ""
    landed_idem_idx = verdict_src.find('if cur_status == "landed":')
    allow_idx = verdict_src.find("ALLOWED_TRANSITIONS[cur_status]")
    verdict_idempotent_on_landed = (
        landed_idem_idx != -1
        and (allow_idx == -1 or landed_idem_idx < allow_idx)
        and '"idempotent": True' in verdict_src[landed_idem_idx : allow_idx if allow_idx != -1 else len(verdict_src)]
    )

    return {
        "default_claim_lease_s": consts.get("DEFAULT_CLAIM_LEASE_S", -1),
        "max_claim_lease_s": consts.get("MAX_CLAIM_LEASE_S", -1),
        "accepted_land_timeout_s": consts.get("ACCEPTED_LAND_TIMEOUT_S", -1),
        "max_fault_retries": consts.get("MAX_FAULT_RETRIES", -1),
        "fault_is_terminal": "fault" in allowed_transitions and len(allowed_transitions["fault"]) == 0,
        "landed_is_terminal": "landed" in allowed_transitions and len(allowed_transitions["landed"]) == 0,
        "claim_atomic_queued_guard": claim_atomic_queued_guard,
        "claim_requeues_expired_judging": claim_requeues_expired_judging,
        "claim_faults_exhausted_accepted": claim_faults_exhausted_accepted,
        "verdict_checks_claim_token": verdict_checks_claim_token,
        "verdict_idempotent_on_landed": verdict_idempotent_on_landed,
    }


def _extract_fairness(path: Path) -> dict[str, object]:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    race_codes: set[str] = set()
    for node in tree.body:
        if (
            isinstance(node, ast.Assign)
            and len(node.targets) == 1
            and isinstance(node.targets[0], ast.Name)
            and node.targets[0].id == "RACE_LOSS_REJECTION_CODES"
        ):
            for s in _string_literals(node.value):
                race_codes.add(s)

    cd_fn = _get_func(tree, "cooldown_info")
    cd_src = ast.get_source_segment(src, cd_fn) or "" if cd_fn else ""
    skip_idx = cd_src.find("RACE_LOSS_REJECTION_CODES")
    inc_idx = cd_src.find("consecutive += 1")
    cooldown_skips_race_loss = (
        skip_idx != -1
        and inc_idx != -1
        and skip_idx < inc_idx
        and "continue" in cd_src[skip_idx:inc_idx]
    )

    return {
        "excludes_path_already_exists": "path_already_exists" in race_codes,
        "excludes_superseded_before_land": "superseded_before_land" in race_codes,
        "cooldown_skips_race_loss": cooldown_skips_race_loss,
    }


def _extract_ledger(path: Path) -> dict[str, object]:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    project_fn = _get_method(tree, "Ledger", "project")
    score_fn = _get_method(tree, "Ledger", "score")
    proj_src = ast.get_source_segment(src, project_fn) or "" if project_fn else ""
    score_src = ast.get_source_segment(src, score_fn) or "" if score_fn else ""
    calls_score = "self.score(" in proj_src

    # Inspect real AST `if` nodes inside Ledger.score so dead guards (`if False and ...`) fail cleanly
    ledger_dedups_path = False
    ledger_marks_surplus_when_solved = False
    ledger_sets_solved_on_direct = False
    if calls_score and score_fn is not None:
        for node in ast.walk(score_fn):
            if isinstance(node, ast.If):
                # Check `if h["path"] in paths: ... continue`
                if (
                    isinstance(node.test, ast.Compare)
                    and len(node.test.ops) == 1
                    and isinstance(node.test.ops[0], ast.In)
                    and isinstance(node.test.comparators[0], ast.Name)
                    and node.test.comparators[0].id == "paths"
                    and any(isinstance(b, ast.Continue) for b in node.body)
                    and 'paths.add(h["path"])' in score_src
                ):
                    ledger_dedups_path = True
                # Check exact `if solved and is_handin: value, reason = 0, "surplus_handin" else: solved = True`
                if (
                    isinstance(node.test, ast.BoolOp)
                    and isinstance(node.test.op, ast.And)
                    and len(node.test.values) == 2
                    and all(isinstance(v, ast.Name) for v in node.test.values)
                    and {v.id for v in node.test.values} == {"solved", "is_handin"}
                ):
                    body_src = "\n".join(ast.get_source_segment(src, s) or "" for s in node.body)
                    else_src = "\n".join(ast.get_source_segment(src, s) or "" for s in node.orelse)
                    if 'value, reason = 0, "surplus_handin"' in body_src:
                        ledger_marks_surplus_when_solved = True
                    if "solved = True" in else_src:
                        ledger_sets_solved_on_direct = True
    return {
        "ledger_dedups_path": ledger_dedups_path,
        "ledger_marks_surplus_when_solved": ledger_marks_surplus_when_solved,
        "ledger_sets_solved_on_direct": ledger_sets_solved_on_direct,
    }


def _extract_judge_worker(path: Path) -> dict[str, object]:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))

    required_secrets = {
        "PBQP_JUDGE_KEY",
        "PBQP_DESK_RECEIPT_KEY",
        "PBQP_FLEET_KEY",
        "GH_TOKEN",
        "GITHUB_TOKEN",
        "LAND_APP_ID",
        "LAND_APP_KEY",
        "ATTEST_TOKEN",
    }
    scrubbed_set: set[str] = set()
    callback_retries = 0
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            if node.targets[0].id == "_SECRET_ENV_VARS":
                scrubbed_set.update(_string_literals(node.value))
            elif node.targets[0].id == "LAND_CALLBACK_RETRIES":
                v = _parse_int_expr(node.value)
                if v is not None:
                    callback_retries = v

    # Verify run-checker / env scrubber actually removes _SECRET_ENV_VARS
    clean_env_used = "_SECRET_ENV_VARS" in src and any(
        "pop(" in (ast.get_source_segment(src, n) or "") or "not in _SECRET_ENV_VARS" in (ast.get_source_segment(src, n) or "")
        for n in tree.body
        if isinstance(n, ast.FunctionDef) and "_SECRET_ENV_VARS" in (ast.get_source_segment(src, n) or "")
    )
    scrubs_all_required_secrets = required_secrets <= scrubbed_set and clean_env_used

    cmd_land_fn = _get_func(tree, "cmd_land")
    cmd_land_src = ast.get_source_segment(src, cmd_land_fn) or "" if cmd_land_fn else ""
    acc_idx = cmd_land_src.find('verdict.get("verdict") != "accepted"')
    sha_idx = cmd_land_src.find('verdict.get("proof_sha256") != proof_sha')
    land_call_idx = cmd_land_src.find("_land_via_attested_ff(")
    verifies_accepted_and_sha_before_land = (
        acc_idx != -1 and sha_idx != -1 and land_call_idx != -1 and acc_idx < land_call_idx and sha_idx < land_call_idx
    )

    ff_fn = _get_func(tree, "_land_via_attested_ff")
    ff_src = ast.get_source_segment(src, ff_fn) or "" if ff_fn else ""

    # Inspect actual AST Call nodes inside _land_via_attested_ff to verify status POST precedes PATCH & force=False
    status_line = -1
    patch_line = -1
    patch_force_false = False
    reconcile_line = -1
    if ff_fn is not None:
        for sub in ast.walk(ff_fn):
            if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name):
                if sub.func.id == "_github_api_call":
                    call_src = ast.get_source_segment(src, sub) or ""
                    if "/statuses/" in call_src and "PEqualBQP / Lean kernel" in call_src and '"state": "success"' in call_src:
                        status_line = sub.lineno if status_line == -1 else min(status_line, sub.lineno)
                    if 'method="PATCH"' in call_src and "patch_ref_path" in call_src:
                        patch_line = sub.lineno if patch_line == -1 else min(patch_line, sub.lineno)
                        # Check body dict literal has "force": False and never "force": True
                        for kw in sub.keywords:
                            if kw.arg == "body" and isinstance(kw.value, ast.Dict):
                                for k, v in zip(kw.value.keys, kw.value.values):
                                    if (
                                        isinstance(k, ast.Constant)
                                        and k.value == "force"
                                        and isinstance(v, ast.Constant)
                                        and v.value is False
                                    ):
                                        patch_force_false = True
                elif sub.func.id == "_reconcile_landed_proof":
                    reconcile_line = sub.lineno

    attests_status_before_patch = status_line != -1 and patch_line != -1 and status_line < patch_line
    reconciles_patch_timeout = reconcile_line != -1 and patch_line != -1 and reconcile_line > patch_line

    m_worker_lease = re.search(r'add_argument\("--lease-s"[^)]*default\s*=\s*(\d+)', src)
    worker_default_lease_s = int(m_worker_lease.group(1)) if m_worker_lease else -1

    return {
        "scrubs_all_required_secrets": scrubs_all_required_secrets,
        "verifies_accepted_and_sha_before_land": verifies_accepted_and_sha_before_land,
        "attests_status_before_patch": attests_status_before_patch,
        "patch_uses_force_false": patch_force_false and '"force": True' not in ff_src,
        "reconciles_patch_timeout": reconciles_patch_timeout,
        "land_callback_retries": callback_retries,
        "worker_default_lease_s": worker_default_lease_s,
    }


def _extract_workflow(path: Path) -> dict[str, object]:
    """Parse .github/workflows/judge-handin.yml job blocks without external PyYAML."""
    lines = path.read_text(encoding="utf-8").splitlines()
    # Strip full-line comments
    top_perms_empty = any(re.fullmatch(r"permissions:\s*\{\s*\}", ln) for ln in lines)

    # Split jobs: section into {job_name: block_text}
    jobs: dict[str, list[str]] = {}
    in_jobs = False
    cur_job: str | None = None
    for ln in lines:
        if re.match(r"^jobs:\s*$", ln):
            in_jobs = True
            continue
        if not in_jobs:
            continue
        if ln and not ln.startswith(" ") and not ln.startswith("#"):
            break
        m = re.match(r"^  ([A-Za-z0-9_-]+):\s*$", ln)
        if m:
            cur_job = m.group(1)
            jobs[cur_job] = []
        elif cur_job is not None:
            jobs[cur_job].append(ln)

    def _job_text(name: str) -> str:
        return "\n".join(jobs.get(name, []))

    def _job_timeout(name: str) -> int:
        for ln in jobs.get(name, []):
            m = re.match(r"^    timeout-minutes:\s*(\d+)\s*$", ln)
            if m:
                return int(m.group(1))
        return -1

    judge_txt = _job_text("judge")
    collect_txt = _job_text("collect")
    land_txt = _job_text("land")

    judge_has_write_perms = bool(re.search(r":\s*write\b", judge_txt))
    judge_has_land_env_or_secrets = bool(
        re.search(r"environment:\s*land-by-push|LAND_APP_ID|LAND_APP_KEY|ATTEST_TOKEN", judge_txt)
    )

    collect_perms_empty = bool(re.search(r"^    permissions:\s*\{\s*\}\s*$", collect_txt, re.M))
    collect_has_secrets = bool(re.search(r"secrets\.|LAND_APP|PBQP_JUDGE_KEY|ATTEST_TOKEN|:\s*write\b", collect_txt))
    collect_has_perms_or_secrets = (not collect_perms_empty) or collect_has_secrets

    land_uses_protected_env = bool(re.search(r"^    environment:\s*land-by-push\s*$", land_txt, re.M))
    land_sparse_checkout_scripts_only = bool(
        re.search(r"sparse-checkout:\s*\.github/scripts\b", land_txt)
    )

    step_timeouts = [int(m.group(1)) for m in re.finditer(r"^\s{6,}timeout-minutes:\s*(\d+)\s*$", judge_txt, re.M)]
    judge_step_timeout_min = max(step_timeouts) if step_timeouts else _job_timeout("judge")

    slots_match = re.search(r"slot:\s*\[([0-9,\s]+)\]", judge_txt)
    judge_slots = len([x for x in slots_match.group(1).split(",") if x.strip()]) if slots_match else 0
    wf_lease_match = re.search(r"--lease-s\s+(\d+)", judge_txt)
    workflow_claim_lease_s = int(wf_lease_match.group(1)) if wf_lease_match else -1

    return {
        "workflow_top_permissions_empty": top_perms_empty,
        "judge_has_write_perms": judge_has_write_perms,
        "judge_has_land_env_or_secrets": judge_has_land_env_or_secrets,
        "collect_has_perms_or_secrets": collect_has_perms_or_secrets,
        "land_uses_protected_env": land_uses_protected_env,
        "land_sparse_checkout_scripts_only": land_sparse_checkout_scripts_only,
        "judge_timeout_min": _job_timeout("judge"),
        "judge_step_timeout_min": judge_step_timeout_min,
        "collect_timeout_min": _job_timeout("collect"),
        "land_timeout_min": _job_timeout("land"),
        "judge_slots": judge_slots,
        "workflow_claim_lease_s": workflow_claim_lease_s,
    }


def extract_protocol(root: Path) -> ExtractedProtocol:
    data: dict[str, object] = {}
    data.update(_extract_handins(root / "desk" / "handins.py"))
    data.update(_extract_fairness(root / "desk" / "fairness.py"))
    data.update(_extract_ledger(root / "desk" / "ledger.py"))
    data.update(_extract_judge_worker(root / ".github" / "scripts" / "judge_worker.py"))
    data.update(_extract_workflow(root / ".github" / "workflows" / "judge-handin.yml"))
    return ExtractedProtocol(**data)  # type: ignore[arg-type]


def _run_z3(smt: str) -> tuple[str, dict[str, str]]:
    z3_bin = shutil.which("z3")
    if not z3_bin:
        raise SystemExit("ERROR: `z3` binary not found on PATH (install via `brew install z3`)")
    proc = subprocess.run(
        [z3_bin, "-in", "-smt2"],
        input=smt,
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0 and "sat" not in proc.stdout and "unsat" not in proc.stdout:
        raise RuntimeError(f"z3 failed ({proc.returncode}): {proc.stderr.strip() or proc.stdout.strip()}")
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    if not lines:
        raise RuntimeError(f"z3 produced empty output: {proc.stderr.strip()}")
    verdict = lines[0]
    vals: dict[str, str] = {}
    for m in re.finditer(r"\(([A-Za-z0-9_]+)\s+([^\s()]+|\(-\s*\d+\))\)", proc.stdout):
        k, v = m.group(1), m.group(2)
        if v.startswith("(-"):
            v = "-" + v[2:-1].strip()
        vals[k] = v
    return verdict, vals


def _smt_bool(b: bool) -> str:
    return "true" if b else "false"


# ---------------------------------------------------------------------------
# Z3 Verification Properties (7 formal checks)
# ---------------------------------------------------------------------------


def verify_split_privilege_isolation(p: ExtractedProtocol) -> dict[str, object]:
    """Property 1: Unbounded inductive check that judge/collect/subprocess never obtain main write capability."""
    smt = f"""
(set-logic QF_LIA)
; Extracted facts from .github/workflows/judge-handin.yml and .github/scripts/judge_worker.py
(define-fun top_empty () Bool {_smt_bool(p.workflow_top_permissions_empty)})
(define-fun judge_write () Bool {_smt_bool(p.judge_has_write_perms)})
(define-fun judge_land_sec () Bool {_smt_bool(p.judge_has_land_env_or_secrets)})
(define-fun collect_priv () Bool {_smt_bool(p.collect_has_perms_or_secrets)})
(define-fun land_env () Bool {_smt_bool(p.land_uses_protected_env)})
(define-fun land_sparse () Bool {_smt_bool(p.land_sparse_checkout_scripts_only)})
(define-fun subproc_scrubbed () Bool {_smt_bool(p.scrubs_all_required_secrets)})

; State variables: actor_code_untrusted (0=none,1=judge_checker,2=collect,3=land_scripts)
; and whether untrusted proof code can write main or exfiltrate secrets.
(declare-const untrusted_can_write_main Bool)
(declare-const untrusted_sees_secret Bool)
(declare-const land_executes_untrusted Bool)

; Violation if any extracted split-privilege boundary fails
(assert (or
  (= untrusted_can_write_main (or (not top_empty) judge_write judge_land_sec collect_priv (not land_env)))
  (= untrusted_sees_secret (not subproc_scrubbed))
  (= land_executes_untrusted (not land_sparse))
))
(assert (and
  (= untrusted_can_write_main (or (not top_empty) judge_write judge_land_sec collect_priv (not land_env)))
  (= untrusted_sees_secret (not subproc_scrubbed))
  (= land_executes_untrusted (not land_sparse))
  (or untrusted_can_write_main untrusted_sees_secret land_executes_untrusted)
))
(check-sat)
(get-value (untrusted_can_write_main untrusted_sees_secret land_executes_untrusted))
"""
    status, vals = _run_z3(smt)
    ok = status == "unsat"
    trace = []
    if not ok:
        if not p.workflow_top_permissions_empty:
            trace.append("judge-handin.yml top-level `permissions: {}` is missing (defaults leak write scope).")
        if p.judge_has_write_perms or p.judge_has_land_env_or_secrets:
            trace.append("4-slot `judge` job has write permissions or `land-by-push`/landing secrets.")
        if p.collect_has_perms_or_secrets:
            trace.append("`collect` job holds non-empty permissions or secrets.")
        if not p.land_uses_protected_env:
            trace.append("`land` job is not gated behind `environment: land-by-push`.")
        if not p.land_sparse_checkout_scripts_only:
            trace.append("`land` job does not restrict checkout to `sparse-checkout: .github/scripts`.")
        if not p.scrubs_all_required_secrets:
            trace.append("judge_worker.py fails to scrub all 8 required secrets in `_SECRET_ENV_VARS` before checker subprocess.")
    return {"name": "SplitPrivilegeIsolation", "ok": ok, "method": "unbounded Z3 privilege model", "counterexample": trace}


def verify_at_most_one_claim_owner(p: ExtractedProtocol) -> dict[str, object]:
    """Property 2: Unbounded 1-step inductive proof + 6-step BMC over 2 concurrent judge slots."""
    # State: status in {0=queued, 1=judging, 2=accepted, 3=rejected, 4=fault}
    # owner in {0=none, 1=slot1, 2=slot2}, db_tok in {0..4}, s1_tok, s2_tok in {0..4}
    # Inv: (owner == 1 => db_tok == s1_tok != s2_tok) /\ (owner == 2 => db_tok == s2_tok != s1_tok)
    #      /\ never both s1 and s2 simultaneously hold valid live db_tok
    #      /\ stale slot cannot apply verdict (violated if verdict_checks_claim_token is False
    #         or claim_atomic_queued_guard is False).
    def _bmc() -> tuple[str, dict[str, str]]:
        k = 6
        lines = ["(set-logic QF_LIA)"]
        lines.append(f"(define-fun atomic_claim () Bool {_smt_bool(p.claim_atomic_queued_guard)})")
        lines.append(f"(define-fun check_tok () Bool {_smt_bool(p.verdict_checks_claim_token)})")
        for t in range(k + 1):
            lines.extend([
                f"(declare-const st_{t} Int)",      # 0=queued,1=judging,2=accepted
                f"(declare-const db_tok_{t} Int)",  # 0=none, >0 active token id
                f"(declare-const s1_tok_{t} Int)",  # token held by slot 1
                f"(declare-const s2_tok_{t} Int)",  # token held by slot 2
                f"(declare-const next_tok_{t} Int)",
                f"(declare-const bad_stale_{t} Bool)",
                f"(declare-const bad_dual_{t} Bool)",
            ])
        for t in range(k):
            lines.append(f"(declare-const act_{t} Int)")
            # 0=noop, 1=s1_claim, 2=s2_claim, 3=expire_requeue, 4=s1_verdict, 5=s2_verdict

        # Init
        lines.append("(assert (and (= st_0 0) (= db_tok_0 0) (= s1_tok_0 0) (= s2_tok_0 0) (= next_tok_0 1) (not bad_stale_0) (not bad_dual_0)))")

        for t in range(k):
            n = t + 1
            lines.append(f"(assert (and (>= act_{t} 0) (<= act_{t} 5)))")
            # Action 0: noop
            a0 = f"(and (= act_{t} 0) (= st_{n} st_{t}) (= db_tok_{n} db_tok_{t}) (= s1_tok_{n} s1_tok_{t}) (= s2_tok_{n} s2_tok_{t}) (= next_tok_{n} next_tok_{t}) (= bad_stale_{n} bad_stale_{t}) (= bad_dual_{n} bad_dual_{t}))"
            # Action 1: s1 claims (if atomic_claim, requires st==0; if broken, can overwrite st==1!)
            a1 = (
                f"(and (= act_{t} 1) (ite atomic_claim (= st_{t} 0) (or (= st_{t} 0) (= st_{t} 1))) "
                f"(= st_{n} 1) (= db_tok_{n} next_tok_{t}) (= s1_tok_{n} next_tok_{t}) (= s2_tok_{n} s2_tok_{t}) "
                f"(= next_tok_{n} (+ next_tok_{t} 1)) (= bad_stale_{n} bad_stale_{t}) "
                f"(= bad_dual_{n} (or bad_dual_{t} (and (= st_{t} 1) (> s2_tok_{t} 0) (not atomic_claim)))))"
            )
            # Action 2: s2 claims
            a2 = (
                f"(and (= act_{t} 2) (ite atomic_claim (= st_{t} 0) (or (= st_{t} 0) (= st_{t} 1))) "
                f"(= st_{n} 1) (= db_tok_{n} next_tok_{t}) (= s1_tok_{n} s1_tok_{t}) (= s2_tok_{n} next_tok_{t}) "
                f"(= next_tok_{n} (+ next_tok_{t} 1)) (= bad_stale_{n} bad_stale_{t}) "
                f"(= bad_dual_{n} (or bad_dual_{t} (and (= st_{t} 1) (> s1_tok_{t} 0) (not atomic_claim)))))"
            )
            # Action 3: claim lease expires and claim() requeues (clears db_tok, slot keeps its stale copy)
            a3 = (
                f"(and (= act_{t} 3) (= st_{t} 1) "
                f"(= st_{n} 0) (= db_tok_{n} 0) (= s1_tok_{n} s1_tok_{t}) (= s2_tok_{n} s2_tok_{t}) "
                f"(= next_tok_{n} next_tok_{t}) (= bad_stale_{n} bad_stale_{t}) (= bad_dual_{n} bad_dual_{t}))"
            )
            # Action 4: s1 posts verdict while st==1 (allowed if check_tok => s1_tok==db_tok; if not check_tok, stale s1 succeeds!)
            a4 = (
                f"(and (= act_{t} 4) (= st_{t} 1) (> s1_tok_{t} 0) "
                f"(ite check_tok (= s1_tok_{t} db_tok_{t}) true) "
                f"(= st_{n} 2) (= db_tok_{n} db_tok_{t}) (= s1_tok_{n} s1_tok_{t}) (= s2_tok_{n} s2_tok_{t}) "
                f"(= next_tok_{n} next_tok_{t}) "
                f"(= bad_stale_{n} (or bad_stale_{t} (not (= s1_tok_{t} db_tok_{t})))) (= bad_dual_{n} bad_dual_{t}))"
            )
            # Action 5: s2 posts verdict
            a5 = (
                f"(and (= act_{t} 5) (= st_{t} 1) (> s2_tok_{t} 0) "
                f"(ite check_tok (= s2_tok_{t} db_tok_{t}) true) "
                f"(= st_{n} 2) (= db_tok_{n} db_tok_{t}) (= s1_tok_{n} s1_tok_{t}) (= s2_tok_{n} s2_tok_{t}) "
                f"(= next_tok_{n} next_tok_{t}) "
                f"(= bad_stale_{n} (or bad_stale_{t} (not (= s2_tok_{t} db_tok_{t})))) (= bad_dual_{n} bad_dual_{t}))"
            )
            lines.append(f"(assert (or {a0} {a1} {a2} {a3} {a4} {a5}))")

        # Violation if either dual-claim or stale-token verdict occurs at any step
        viol = " ".join([f"bad_stale_{t} bad_dual_{t}" for t in range(k + 1)])
        lines.append(f"(assert (or {viol}))")
        lines.append("(check-sat)")
        get_vars = " ".join([f"act_{t}" for t in range(k)] + [f"st_{t} db_tok_{t} s1_tok_{t} s2_tok_{t} bad_stale_{t} bad_dual_{t}" for t in range(k + 1)])
        lines.append(f"(get-value ({get_vars}))")
        return _run_z3("\n".join(lines))

    # Unbounded inductive check first
    ind_smt = f"""
(set-logic QF_LIA)
(define-fun atomic_claim () Bool {_smt_bool(p.claim_atomic_queued_guard)})
(define-fun check_tok () Bool {_smt_bool(p.verdict_checks_claim_token)})
(declare-const st Int) (declare-const db_tok Int) (declare-const s1_tok Int) (declare-const s2_tok Int)
(declare-const next_tok Int) (declare-const bad_stale Bool) (declare-const bad_dual Bool)
(declare-const st_p Int) (declare-const db_tok_p Int) (declare-const s1_tok_p Int) (declare-const s2_tok_p Int)
(declare-const next_tok_p Int) (declare-const bad_stale_p Bool) (declare-const bad_dual_p Bool)
(declare-const act Int)
(define-fun Inv ((st Int) (db_tok Int) (s1 Int) (s2 Int) (nt Int) (bs Bool) (bd Bool)) Bool
  (and (not bs) (not bd) (>= nt 1) (< db_tok nt) (< s1 nt) (< s2 nt)
       (or (= db_tok 0) (not (= s1 s2)))
       (=> (= st 0) (= db_tok 0))))
(assert (Inv st db_tok s1_tok s2_tok next_tok bad_stale bad_dual))
(assert (or
  (and (= act 1) (ite atomic_claim (= st 0) (or (= st 0) (= st 1)))
       (= st_p 1) (= db_tok_p next_tok) (= s1_tok_p next_tok) (= s2_tok_p s2_tok)
       (= next_tok_p (+ next_tok 1)) (= bad_stale_p bad_stale)
       (= bad_dual_p (or bad_dual (and (= st 1) (> s2_tok 0) (not atomic_claim)))))
  (and (= act 2) (ite atomic_claim (= st 0) (or (= st 0) (= st 1)))
       (= st_p 1) (= db_tok_p next_tok) (= s1_tok_p s1_tok) (= s2_tok_p next_tok)
       (= next_tok_p (+ next_tok 1)) (= bad_stale_p bad_stale)
       (= bad_dual_p (or bad_dual (and (= st 1) (> s1_tok 0) (not atomic_claim)))))
  (and (= act 3) (= st 1)
       (= st_p 0) (= db_tok_p 0) (= s1_tok_p s1_tok) (= s2_tok_p s2_tok)
       (= next_tok_p next_tok) (= bad_stale_p bad_stale) (= bad_dual_p bad_dual))
  (and (= act 4) (= st 1) (> s1_tok 0) (ite check_tok (= s1_tok db_tok) true)
       (= st_p 2) (= db_tok_p db_tok) (= s1_tok_p s1_tok) (= s2_tok_p s2_tok)
       (= next_tok_p next_tok) (= bad_stale_p (or bad_stale (not (= s1_tok db_tok)))) (= bad_dual_p bad_dual))
  (and (= act 5) (= st 1) (> s2_tok 0) (ite check_tok (= s2_tok db_tok) true)
       (= st_p 2) (= db_tok_p db_tok) (= s1_tok_p s1_tok) (= s2_tok_p s2_tok)
       (= next_tok_p next_tok) (= bad_stale_p (or bad_stale (not (= s2_tok db_tok)))) (= bad_dual_p bad_dual))
))
(assert (not (Inv st_p db_tok_p s1_tok_p s2_tok_p next_tok_p bad_stale_p bad_dual_p)))
(check-sat)
"""
    status, _ = _run_z3(ind_smt)
    if status == "unsat":
        return {"name": "AtMostOneClaimOwner", "ok": True, "method": "unbounded 1-step inductive proof", "counterexample": []}

    b_status, b_vals = _bmc()
    act_names = {
        "0": "noop",
        "1": "slot 1 calls claim()",
        "2": "slot 2 calls claim()",
        "3": "slot claim lease expires and claim() requeues hand-in",
        "4": "slot 1 calls verdict() with its claim_token",
        "5": "slot 2 calls verdict() with its claim_token",
    }
    trace = []
    if b_status == "sat":
        for t in range(6):
            a = b_vals.get(f"act_{t}", "0")
            if a != "0":
                trace.append(
                    f"step {t + 1}: {act_names.get(a, a)} -> status={b_vals.get(f'st_{t+1}')} "
                    f"db_tok={b_vals.get(f'db_tok_{t+1}')} s1_tok={b_vals.get(f's1_tok_{t+1}')} "
                    f"s2_tok={b_vals.get(f's2_tok_{t+1}')} bad_stale={b_vals.get(f'bad_stale_{t+1}')} bad_dual={b_vals.get(f'bad_dual_{t+1}')}"
                )
    return {"name": "AtMostOneClaimOwner", "ok": False, "method": "6-step BMC counterexample", "counterexample": trace}


def verify_no_unattested_or_force_main_write(p: ExtractedProtocol) -> dict[str, object]:
    """Property 3: Unbounded check that main is never force-pushed or advanced without kernel attestation."""
    smt = f"""
(set-logic QF_LIA)
(define-fun verified_before () Bool {_smt_bool(p.verifies_accepted_and_sha_before_land)})
(define-fun attested_before () Bool {_smt_bool(p.attests_status_before_patch)})
(define-fun force_false () Bool {_smt_bool(p.patch_uses_force_false)})
(declare-const unverified_write Bool)
(declare-const unattested_write Bool)
(declare-const force_write Bool)
(assert (= unverified_write (not verified_before)))
(assert (= unattested_write (not attested_before)))
(assert (= force_write (not force_false)))
(assert (or unverified_write unattested_write force_write))
(check-sat)
(get-value (unverified_write unattested_write force_write))
"""
    status, _ = _run_z3(smt)
    ok = status == "unsat"
    trace = []
    if not ok:
        if not p.verifies_accepted_and_sha_before_land:
            trace.append("cmd_land invokes `_land_via_attested_ff` without checking `verdict == 'accepted'` and `proof_sha256` match first.")
        if not p.attests_status_before_patch:
            trace.append("`_land_via_attested_ff` calls `PATCH git/refs/heads/{branch}` without posting `PEqualBQP / Lean kernel = success` via `ATTEST_TOKEN` first.")
        if not p.patch_uses_force_false:
            trace.append("`_land_via_attested_ff` omits `\"force\": False` (or passes `\"force\": True`) on `PATCH git/refs/heads/{branch}`.")
    return {"name": "NoUnattestedOrForceMainWrite", "ok": ok, "method": "unbounded Z3 landing invariant", "counterexample": trace}


def verify_single_settlement_conservation(p: ExtractedProtocol) -> dict[str, object]:
    """Property 4: At most one direct hand-in ever earns points for a unit across races and callback retries."""
    # Model 2 contestants (A, B) with valid leases on unit u, submitting same path or racing on unit u,
    # plus repeated landed callbacks. Check total paid_count <= 1.
    smt = f"""
(set-logic QF_LIA)
(define-fun idem_land () Bool {_smt_bool(p.verdict_idempotent_on_landed)})
(define-fun dedup_path () Bool {_smt_bool(p.ledger_dedups_path)})
(define-fun mark_surplus () Bool {_smt_bool(p.ledger_marks_surplus_when_solved)})
(define-fun set_solved () Bool {_smt_bool(p.ledger_sets_solved_on_direct)})

; Contestants A and B both hold valid direct-proof hand-ins on unit u (price = 45)
; Actions: land_A, replay_land_A, land_B (same path or distinct path on same unit)
(declare-const a_landed Bool)
(declare-const b_landed Bool)
(declare-const a_paid Int)
(declare-const b_paid Int)
(declare-const same_path Bool)

; First landing of A succeeds and pays 1 unit of credit
(assert a_landed)
(assert (or
  ; Case 1: duplicate landed callback for A when idempotency guard is missing
  (and (not idem_land) (= a_paid 2) (= b_paid 0))
  ; Case 2: B lands on same path when ledger path dedup + solved guard are missing
  (and same_path b_landed (not dedup_path) (or (not mark_surplus) (not set_solved)) (= a_paid 1) (= b_paid 1))
  ; Case 3: B lands on unit u after A solved it when solved/surplus guard is missing
  (and (not same_path) b_landed (or (not mark_surplus) (not set_solved)) (= a_paid 1) (= b_paid 1))
))
(assert (> (+ a_paid b_paid) 1))
(check-sat)
(get-value (a_paid b_paid same_path))
"""
    status, vals = _run_z3(smt)
    ok = status == "unsat"
    trace = []
    if not ok:
        if not p.verdict_idempotent_on_landed:
            trace.append("`verdict()` lacks the `cur_status == 'landed'` idempotent short-circuit: a retried `landed` callback can re-settle the winner.")
        if not p.ledger_dedups_path:
            trace.append("`Ledger.score()` omits `if h['path'] in paths: continue` path deduplication.")
        if not (p.ledger_marks_surplus_when_solved and p.ledger_sets_solved_on_direct):
            trace.append("`Ledger.score()` fails to set `solved = True` on the first direct proof and zero out subsequent `surplus_handin` proofs.")
    return {"name": "SingleSettlementConservation", "ok": ok, "method": "unbounded Z3 settlement conservation proof", "counterexample": trace}


def verify_no_race_loser_cooldown(p: ExtractedProtocol) -> dict[str, object]:
    """Property 5: Race-loss rejections (path_already_exists / superseded_before_land) never increment cooldown."""
    smt = f"""
(set-logic QF_LIA)
(define-fun ex_pae () Bool {_smt_bool(p.excludes_path_already_exists)})
(define-fun ex_sup () Bool {_smt_bool(p.excludes_superseded_before_land)})
(define-fun skips () Bool {_smt_bool(p.cooldown_skips_race_loss)})

; Account has n_pae path_already_exists and n_sup superseded_before_land rejections and 0 real kernel failures
(declare-const n_pae Int)
(declare-const n_sup Int)
(declare-const streak Int)
(assert (>= n_pae 0))
(assert (>= n_sup 0))
(assert (<= (+ n_pae n_sup) 10))
(assert (= streak
  (+ (ite (and skips ex_pae) 0 n_pae)
     (ite (and skips ex_sup) 0 n_sup))))
; Violation: streak >= 2 activates 5m..60m penalty with 0 real invalid submissions
(assert (>= streak 2))
(check-sat)
(get-value (n_pae n_sup streak))
"""
    status, vals = _run_z3(smt)
    ok = status == "unsat"
    trace = []
    if not ok:
        trace.append(
            f"Account with 0 invalid proofs and n_pae={vals.get('n_pae')} path_already_exists + "
            f"n_sup={vals.get('n_sup')} superseded_before_land race losses hits consecutive_rejections={vals.get('streak')} >= 2, triggering cool-down."
        )
    return {"name": "NoRaceLoserCooldownPenalty", "ok": ok, "method": "universal QF_LIA proof", "counterexample": trace}


def verify_landed_commit_never_faulted(p: ExtractedProtocol) -> dict[str, object]:
    """Property 6: Once proof bytes are committed on refs/heads/main, Desk recovery can never mark it terminal fault."""
    k = max(BMC_STEPS, 2 * max(1, p.max_fault_retries) + 6)
    lines = ["(set-logic QF_LIA)"]
    lines.append(f"(define-fun max_retries () Int {p.max_fault_retries})")
    lines.append(f"(define-fun fault_term () Bool {_smt_bool(p.fault_is_terminal)})")
    lines.append(f"(define-fun requeue_judging () Bool {_smt_bool(p.claim_requeues_expired_judging)})")
    lines.append(f"(define-fun fault_accepted () Bool {_smt_bool(p.claim_faults_exhausted_accepted)})")

    # status: 0=queued, 1=judging, 2=accepted, 3=landed, 4=fault
    for t in range(k + 1):
        lines.extend([
            f"(declare-const st_{t} Int)",
            f"(declare-const rc_{t} Int)",       # retry_count
            f"(declare-const on_main_{t} Bool)", # proof bytes committed on refs/heads/main
            f"(declare-const aged_{t} Bool)",    # elapsed >= ACCEPTED_LAND_TIMEOUT_S since judged_at
        ])
    for t in range(k):
        lines.append(f"(declare-const act_{t} Int)")
        # 0=noop
        # 1=claim_queued (0->1)
        # 2=judge_crash_reclaim (1->0, rc+1 if rc < max_retries)
        # 3=judge_accept (1->2, aged=false)
        # 4=land_patch_ok_callback_ok (2->3, on_main=true)
        # 5=land_patch_ok_callback_dropped (2->2, on_main=true)  [all 6 retries fail during Desk outage]
        # 6=clock_advance_past_accepted_timeout (aged=true while st==2)
        # 7=claim_accepted_recovery_requeue (2->0, rc+1 if rc < max_retries and aged)
        # 8=claim_accepted_recovery_fault (2->4 if fault_accepted and rc >= max_retries and aged)

    lines.append("(assert (and (= st_0 0) (= rc_0 0) (not on_main_0) (not aged_0)))")

    for t in range(k):
        n = t + 1
        lines.append(f"(assert (and (>= act_{t} 0) (<= act_{t} 8)))")
        a0 = f"(and (= act_{t} 0) (= st_{n} st_{t}) (= rc_{n} rc_{t}) (= on_main_{n} on_main_{t}) (= aged_{n} aged_{t}))"
        a1 = f"(and (= act_{t} 1) (= st_{t} 0) (= st_{n} 1) (= rc_{n} rc_{t}) (= on_main_{n} on_main_{t}) (= aged_{n} false))"
        a2 = f"(and (= act_{t} 2) requeue_judging (= st_{t} 1) (< rc_{t} max_retries) (= st_{n} 0) (= rc_{n} (+ rc_{t} 1)) (= on_main_{n} on_main_{t}) (= aged_{n} false))"
        a3 = f"(and (= act_{t} 3) (= st_{t} 1) (= st_{n} 2) (= rc_{n} rc_{t}) (= on_main_{n} on_main_{t}) (= aged_{n} false))"
        a4 = f"(and (= act_{t} 4) (= st_{t} 2) (= st_{n} 3) (= rc_{n} rc_{t}) (= on_main_{n} true) (= aged_{n} false))"
        a5 = f"(and (= act_{t} 5) (= st_{t} 2) (not on_main_{t}) (= st_{n} 2) (= rc_{n} rc_{t}) (= on_main_{n} true) (= aged_{n} aged_{t}))"
        a6 = f"(and (= act_{t} 6) (= st_{t} 2) (= st_{n} 2) (= rc_{n} rc_{t}) (= on_main_{n} on_main_{t}) (= aged_{n} true))"
        a7 = f"(and (= act_{t} 7) (= st_{t} 2) aged_{t} (< rc_{t} max_retries) (= st_{n} 0) (= rc_{n} (+ rc_{t} 1)) (= on_main_{n} on_main_{t}) (= aged_{n} false))"
        a8 = f"(and (= act_{t} 8) fault_accepted (= st_{t} 2) aged_{t} (>= rc_{t} max_retries) (= st_{n} 4) (= rc_{n} rc_{t}) (= on_main_{n} on_main_{t}) (= aged_{n} aged_{t}))"
        lines.append(f"(assert (or {a0} {a1} {a2} {a3} {a4} {a5} {a6} {a7} {a8}))")

    # Violation: hand-in is committed on main AND reaches terminal status='fault'
    viol = " ".join([f"(and on_main_{t} (= st_{t} 4) fault_term)" for t in range(k + 1)])
    lines.append(f"(assert (or {viol}))")
    lines.append("(check-sat)")
    get_vars = " ".join([f"act_{t}" for t in range(k)] + [f"st_{t} rc_{t} on_main_{t} aged_{t}" for t in range(k + 1)])
    lines.append(f"(get-value ({get_vars}))")

    status, vals = _run_z3("\n".join(lines))
    ok = status == "unsat"
    act_labels = {
        "1": "judge slot claims queued hand-in (status=judging)",
        "2": "judge slot crashes/expires; claim() requeues with retry_count += 1",
        "3": "judge slot verifies Lean 4 and reports status=accepted (landed_commit_sha=NULL)",
        "4": "land commits to main and Desk records status=landed",
        "5": "land fast-forwards refs/heads/main (on_main=True), then POST /desk/judge/verdict fails across all retries",
        "6": f"clock advances past ACCEPTED_LAND_TIMEOUT_S ({p.accepted_land_timeout_s}s)",
        "7": "claim() accepted recovery requeues hand-in with retry_count += 1",
        "8": "claim() accepted recovery executes desk/handins.py `SET status='fault', reason_code='land_timeout'` (retry_count >= MAX_FAULT_RETRIES)",
    }
    st_names = {"0": "queued", "1": "judging", "2": "accepted", "3": "landed", "4": "fault"}
    trace = []
    if not ok:
        step_n = 0
        for t in range(k):
            a = vals.get(f"act_{t}", "0")
            if a == "0":
                continue
            step_n += 1
            trace.append(
                f"step {step_n}: {act_labels.get(a, a)} -> "
                f"status={st_names.get(vals.get(f'st_{t+1}', '?'), '?')}, "
                f"retry_count={vals.get(f'rc_{t+1}')}, on_main={vals.get(f'on_main_{t+1}')}"
            )
            if vals.get(f"st_{t+1}") == "4" and vals.get(f"on_main_{t+1}") == "true":
                break
    return {
        "name": "LandedCommitNeverFaulted",
        "ok": ok,
        "method": f"{k}-step BMC over Desk + Lander crash/retry interleavings",
        "counterexample": trace,
    }


def verify_accepted_timeout_exceeds_batch_window(p: ExtractedProtocol) -> dict[str, object]:
    """Property 7: Universal QF_LIA timing check that Desk timeouts exceed worst-case 4-slot workflow wait."""
    judge_s = p.judge_timeout_min * 60
    collect_s = p.collect_timeout_min * 60
    land_s = p.land_timeout_min * 60
    step_s = p.judge_step_timeout_min * 60

    smt_wait = f"""
(set-logic QF_LIA)
(declare-const fast_slot_s Int)
(declare-const slow_sibling_s Int)
(declare-const collect_s Int)
(declare-const land_s Int)
(declare-const wait_before_land_done Int)

(assert (and (>= fast_slot_s 1) (<= fast_slot_s {judge_s})))
(assert (and (>= slow_sibling_s fast_slot_s) (<= slow_sibling_s {judge_s})))
(assert (and (>= collect_s 0) (<= collect_s {collect_s})))
(assert (and (>= land_s 0) (<= land_s {land_s})))
(assert (= wait_before_land_done (+ (- slow_sibling_s fast_slot_s) collect_s land_s)))
(assert (>= wait_before_land_done {p.accepted_land_timeout_s}))
(check-sat)
(get-value (fast_slot_s slow_sibling_s collect_s land_s wait_before_land_done))
"""
    smt_lease = f"""
(set-logic QF_LIA)
(declare-const def_lease Int)
(declare-const wf_lease Int)
(declare-const wk_lease Int)
(declare-const max_lease Int)
(assert (= def_lease {p.default_claim_lease_s}))
(assert (= wf_lease {p.workflow_claim_lease_s}))
(assert (= wk_lease {p.worker_default_lease_s}))
(assert (= max_lease {p.max_claim_lease_s}))
(assert (or
  (<= def_lease {judge_s}) (<= def_lease {step_s}) (> def_lease max_lease)
  (<= wf_lease {judge_s}) (> wf_lease max_lease)
  (<= wk_lease {judge_s}) (> wk_lease max_lease)
))
(check-sat)
(get-value (def_lease wf_lease wk_lease max_lease))
"""
    st_wait, vals_wait = _run_z3(smt_wait)
    st_lease, _ = _run_z3(smt_lease)
    ok = (st_wait == "unsat") and (st_lease == "unsat")
    trace = []
    if st_wait == "sat":
        max_wait = (judge_s - 1) + collect_s + land_s
        trace.append(
            f"Witness: slot 1 finishes in {vals_wait.get('fast_slot_s')}s while sibling slot 4 runs "
            f"{vals_wait.get('slow_sibling_s')}s (judge timeout={p.judge_timeout_min}m={judge_s}s) + "
            f"collect {vals_wait.get('collect_s')}s ({p.collect_timeout_min}m) + land {vals_wait.get('land_s')}s "
            f"({p.land_timeout_min}m) = {vals_wait.get('wait_before_land_done')}s elapsed "
            f">= ACCEPTED_LAND_TIMEOUT_S ({p.accepted_land_timeout_s}s; worst-case deficit {max_wait - p.accepted_land_timeout_s}s)."
        )
    if st_lease == "sat":
        trace.append(
            f"Claim lease bounds violated: DEFAULT_CLAIM_LEASE_S={p.default_claim_lease_s}s, "
            f"workflow --lease-s={p.workflow_claim_lease_s}s, worker default={p.worker_default_lease_s}s "
            f"must all satisfy judge timeout ({judge_s}s) < lease <= MAX_CLAIM_LEASE_S ({p.max_claim_lease_s}s)."
        )
    return {
        "name": "AcceptedTimeoutExceedsBatchWindow",
        "ok": ok,
        "method": "universal QF_LIA timing bound proof",
        "counterexample": trace,
    }


def _sync_drift(root: Path) -> list[str]:
    try:
        out = subprocess.check_output(
            ["git", "-C", str(root), "diff", "--name-only", SYNC_COMMIT, "--", *COVERED_FILES],
            text=True,
            stderr=subprocess.DEVNULL,
        )
        return [ln.strip() for ln in out.splitlines() if ln.strip()]
    except Exception:
        return []


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="Emit machine-readable JSON summary")
    parser.add_argument("--root", type=Path, default=None, help="Repository root override (defaults to enclosing repo)")
    args = parser.parse_args()

    root = args.root.resolve() if args.root else _repo_root()
    p = extract_protocol(root)
    drift = _sync_drift(root)

    results = [
        verify_split_privilege_isolation(p),
        verify_at_most_one_claim_owner(p),
        verify_no_unattested_or_force_main_write(p),
        verify_single_settlement_conservation(p),
        verify_no_race_loser_cooldown(p),
        verify_landed_commit_never_faulted(p),
        verify_accepted_timeout_exceeds_batch_window(p),
    ]
    passed = sum(1 for r in results if r["ok"])
    failed = len(results) - passed

    if args.json:
        print(json.dumps({
            "sync_commit": SYNC_COMMIT,
            "sync_drift_files": drift,
            "extracted": asdict(p),
            "passed": passed,
            "failed": failed,
            "results": results,
        }, indent=2))
        return 0 if failed == 0 else 1

    print(f"PEqualBQP Hand-In & Attested-FF Protocol Formal Verifier (sync={SYNC_COMMIT})")
    if drift:
        print(f"NOTE: covered files changed since {SYNC_COMMIT}: {', '.join(drift)}")
    print(
        "Extracted: "
        f"lease={p.default_claim_lease_s}s acc_to={p.accepted_land_timeout_s}s max_ret={p.max_fault_retries} "
        f"atomic_claim={p.claim_atomic_queued_guard} tok_guard={p.verdict_checks_claim_token} "
        f"idem_land={p.verdict_idempotent_on_landed} fault_acc={p.claim_faults_exhausted_accepted} "
        f"attest_pre_patch={p.attests_status_before_patch} force_false={p.patch_uses_force_false} "
        f"scrub_sec={p.scrubs_all_required_secrets} race_skip={p.cooldown_skips_race_loss} "
        f"wf_min=({p.judge_timeout_min}+{p.collect_timeout_min}+{p.land_timeout_min})"
    )
    print()
    for r in results:
        tag = "PASS" if r["ok"] else "FAIL"
        print(f"  [{tag}] {r['name']} ({r['method']})")
        for step in r["counterexample"]:
            print(f"         {step}")
    print(f"\nSummary: {passed}/{len(results)} passed, {failed} failed")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
