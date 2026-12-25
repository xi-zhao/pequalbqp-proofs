#!/usr/bin/env python3
"""Decoupled judge worker and bot-direct landing CLI for Direct Hand-In Queue (PR-04).

Standard library only. Supports:
  - claim:          POST /desk/judge/claim (HMAC with PBQP_JUDGE_KEY)
  - run-checker:    Execute pinned OCI checker image (or --local checker_entry.py)
  - report-verdict: POST /desk/judge/verdict (HMAC with PBQP_JUDGE_KEY)
  - land:           Create single-file commit on main via GitHub Contents API (or --dry-run-land)
                    and post status=landed to POST /desk/judge/verdict
"""

from __future__ import annotations

import argparse
import base64
import hashlib
import hmac
import http.client
import ipaddress
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from urllib.error import HTTPError, URLError
from urllib.parse import quote, urlsplit
from urllib.request import HTTPRedirectHandler, ProxyHandler, Request, build_opener

GITHUB_API_ORIGIN = "https://api.github.com"
USER_AGENT = "PEqualBQP-JudgeWorker/1"
MAX_RESP_BYTES = 2 * 1024 * 1024
RETRYABLE_HTTP_CODES = frozenset({408, 429, 500, 502, 503, 504})
LAND_CALLBACK_RETRIES = 6
LAND_CALLBACK_BACKOFFS = (1.0, 2.0, 4.0, 8.0, 12.0)

HANDIN_ID_RE = re.compile(r"[a-z0-9_-]{8,64}")
PROOF_PATH_RE = re.compile(
    r"lean/PEqualBQP/Outside/(?:L_[a-z0-9_]+|R_[a-z0-9_]+_[1-9][0-9]{0,2})\.lean"
)
SHA40_RE = re.compile(r"[0-9a-f]{40}")
SHA64_RE = re.compile(r"[0-9a-f]{64}")
REPO_RE = re.compile(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+")
BRANCH_RE = re.compile(r"[A-Za-z0-9._/-]{1,128}")
IMPORT_MOD_RE = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*")

_SECRET_ENV_VARS = frozenset(
    {
        "PBQP_JUDGE_KEY",
        "PBQP_DESK_RECEIPT_KEY",
        "PBQP_FLEET_KEY",
        "GH_TOKEN",
        "GITHUB_TOKEN",
        "LAND_APP_ID",
        "LAND_APP_KEY",
        "ATTEST_TOKEN",
    }
)


class WorkerError(RuntimeError):
    """Fail-closed operational error in judge_worker.py."""


class _NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def _is_loopback_host(host: str) -> bool:
    if host == "localhost":
        return True
    try:
        return ipaddress.ip_address(host).is_loopback
    except ValueError:
        return False


def normalize_desk_url(raw_url: str) -> str:
    if not raw_url or not re.fullmatch(r"[!-~]+", raw_url) or any(c in raw_url for c in "@?#\\%"):
        raise WorkerError("PBQP_DESK_URL is missing or malformed")
    parts = urlsplit(raw_url)
    host = parts.hostname or ""
    if not re.fullmatch(r"(?:[A-Za-z0-9.-]+|\[[0-9A-Fa-f:]+\])(?::[0-9]+)?", parts.netloc):
        raise WorkerError("PBQP_DESK_URL has invalid host")
    if parts.scheme != "https" and not (parts.scheme == "http" and _is_loopback_host(host)):
        raise WorkerError("PBQP_DESK_URL must use HTTPS (or loopback HTTP for local testing)")
    path = parts.path.rstrip("/")
    if path and any(s in (".", "..") or not re.fullmatch(r"[A-Za-z0-9._~-]+", s) for s in path[1:].split("/")):
        raise WorkerError("PBQP_DESK_URL has invalid path")
    authority = f"[{host}]" if ":" in host else host
    if parts.port is not None and parts.port != (443 if parts.scheme == "https" else 80):
        authority += f":{parts.port}"
    return f"{parts.scheme}://{authority}{path}" + ("" if path.endswith("/desk") else "/desk")


def _build_desk_opener(base_url: str):
    handlers = [_NoRedirect()]
    if base_url.startswith("http:"):
        handlers.append(ProxyHandler({}))
    return build_opener(*handlers)


def signed_desk_post(
    desk_url: str,
    endpoint: str,
    judge_key: str,
    payload: dict,
    *,
    timeout_s: float = 15.0,
    retries: int = 3,
    backoff_s: float = 0.5,
    backoff_schedule: tuple[float, ...] | None = None,
) -> dict:
    if not judge_key or len(judge_key.encode("utf-8")) < 32:
        raise WorkerError("PBQP_JUDGE_KEY is missing or shorter than 32 bytes")
    base = normalize_desk_url(desk_url)
    url = f"{base}/{endpoint.lstrip('/')}"
    body = json.dumps(payload, separators=(",", ":"), ensure_ascii=False, allow_nan=False).encode("utf-8")
    opener = _build_desk_opener(base)
    key_bytes = judge_key.encode("utf-8")

    last_err: Exception | None = None
    for attempt in range(max(1, retries)):
        stamp = str(int(time.time()))
        sig = hmac.digest(key_bytes, stamp.encode("ascii") + b"." + body, "sha256").hex()
        req = Request(
            url,
            data=body,
            method="POST",
            headers={
                "Content-Type": "application/json",
                "Accept": "application/json",
                "User-Agent": USER_AGENT,
                "X-PBQP-Timestamp": stamp,
                "X-PBQP-Signature": f"sha256={sig}",
            },
        )
        try:
            with opener.open(req, timeout=timeout_s) as resp:
                raw = resp.read(MAX_RESP_BYTES + 1)
                if len(raw) > MAX_RESP_BYTES:
                    raise WorkerError("Desk response exceeded size limit")
                data = json.loads(raw.decode("utf-8"))
                if not isinstance(data, dict):
                    raise WorkerError("Desk returned non-object JSON")
                return data
        except HTTPError as exc:
            last_err = exc
            err_body = exc.read(4096).decode("utf-8", errors="replace")
            is_retryable = exc.code in RETRYABLE_HTTP_CODES or 500 <= exc.code < 600
            if not is_retryable or attempt + 1 >= retries:
                raise WorkerError(f"Desk {endpoint} failed with HTTP {exc.code}: {err_body}") from exc
        except (OSError, URLError, http.client.HTTPException, ValueError) as exc:
            last_err = exc
            if attempt + 1 >= retries:
                raise WorkerError(f"Desk {endpoint} request failed: {type(exc).__name__}: {exc}") from exc
        if backoff_schedule is not None and len(backoff_schedule) > 0:
            delay = float(backoff_schedule[min(attempt, len(backoff_schedule) - 1)])
        else:
            delay = backoff_s * (2 ** attempt)
        time.sleep(delay)
    raise WorkerError(f"Desk {endpoint} failed: {last_err}")


def _post_desk_verdict(
    desk_url: str,
    judge_key: str,
    payload: dict,
    *,
    retries: int = LAND_CALLBACK_RETRIES,
    backoff_schedule: tuple[float, ...] = LAND_CALLBACK_BACKOFFS,
) -> dict:
    return signed_desk_post(
        desk_url,
        "/judge/verdict",
        judge_key,
        payload,
        retries=retries,
        backoff_schedule=backoff_schedule,
    )


def _write_github_output(path_str: str | None, fields: dict[str, object]) -> None:
    if not path_str:
        return
    lines = []
    for k, v in fields.items():
        val = "" if v is None else str(v)
        if "\n" in val or "\r" in val:
            raise WorkerError(f"unsafe newline in GitHub output field {k}")
        lines.append(f"{k}={val}\n")
    with open(path_str, "a", encoding="utf-8") as handle:
        handle.writelines(lines)


def _sanitized_checker_env(imports: list[str]) -> dict[str, str]:
    env = {k: v for k, v in os.environ.items() if k not in _SECRET_ENV_VARS}
    clean_imports = [m for m in imports if IMPORT_MOD_RE.fullmatch(m)]
    if clean_imports:
        env["PEQUALBQP_ALLOWED_IMPORTS"] = " ".join(clean_imports)
    return env


def _compute_verdict_fingerprint(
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
        "schema": "pbqp-verdict/1",
        "verdict": verdict,
        "kind": kind,
        "proof_sha256": proof_sha256,
        "statement_sha256": statement_sha256,
        "reason_code": reason_code,
        "manifest": manifest,
        "children": children,
    }
    return hashlib.sha256(
        json.dumps(canonical, separators=(",", ":"), sort_keys=True, ensure_ascii=False).encode("utf-8")
    ).hexdigest()


def _build_verdict_doc(
    *,
    verdict: str,
    kind: str,
    proof_sha256: str,
    statement_sha256: str,
    reason_code: str | None,
    fact: str,
    fix: str,
) -> dict:
    return {
        "schema": "pbqp-verdict/1",
        "verdict": verdict,
        "kind": kind,
        "proof_sha256": proof_sha256,
        "statement_sha256": statement_sha256,
        "fingerprint": _compute_verdict_fingerprint(
            verdict=verdict,
            kind=kind,
            proof_sha256=proof_sha256,
            statement_sha256=statement_sha256,
            reason_code=reason_code,
            manifest=None,
            children=[],
        ),
        "reason_code": reason_code,
        "manifest": None,
        "children": [],
        "fact": fact[:1000],
        "fix": fix,
    }


def _fallback_fault_verdict(kind: str, proof_sha256: str, statement_sha256: str, fact: str) -> dict:
    return _build_verdict_doc(
        verdict="fault",
        kind=kind,
        proof_sha256=proof_sha256,
        statement_sha256=statement_sha256,
        reason_code=None,
        fact=fact,
        fix="Inspect checker container/runtime logs and retry.",
    )


def _parse_verdict_stdout(stdout_text: str) -> dict | None:
    for line in reversed(stdout_text.splitlines()):
        stripped = line.strip()
        if not stripped.startswith("{"):
            continue
        try:
            obj = json.loads(stripped)
        except ValueError:
            continue
        if (
            isinstance(obj, dict)
            and obj.get("schema") == "pbqp-verdict/1"
            and obj.get("verdict") in ("accepted", "rejected", "fault")
        ):
            return obj
    return None


def cmd_claim(args: argparse.Namespace) -> int:
    lease_s = int(args.lease_s)
    if lease_s <= 0:
        raise WorkerError("lease_s must be positive")
    judge_key = os.environ.pop("PBQP_JUDGE_KEY", "")
    desk_url = args.desk_url or os.environ.get("PBQP_DESK_URL", "")
    worker_id = args.worker_id or (
        f"gha-{os.environ.get('GITHUB_RUN_ID', 'local')}-{os.environ.get('GITHUB_RUN_ATTEMPT', '1')}"
    )
    res = signed_desk_post(
        desk_url,
        "/judge/claim",
        judge_key,
        {"worker_id": worker_id, "lease_s": lease_s},
    )
    if not res.get("claimed"):
        _write_github_output(args.github_output, {"claimed": "false"})
        print(json.dumps({"claimed": False}, sort_keys=True))
        return 0

    handin = res.get("handin")
    if not isinstance(handin, dict) or not HANDIN_ID_RE.fullmatch(handin.get("id", "")):
        raise WorkerError("invalid handin payload in claim response")
    if not PROOF_PATH_RE.fullmatch(handin.get("path", "")):
        raise WorkerError("claimed handin has invalid proof path")
    blob = handin.get("content_blob")
    if not isinstance(blob, str):
        raise WorkerError("claimed handin missing content_blob")
    blob_bytes = blob.encode("utf-8")
    if hashlib.sha256(blob_bytes).hexdigest() != handin.get("proof_sha256"):
        raise WorkerError("claimed handin proof_sha256 mismatch")

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    proof_file = out_dir / "proof.lean"
    stmt_file = out_dir / "statement.txt"
    meta_file = out_dir / "handin.json"

    proof_file.write_bytes(blob_bytes)
    stmt_text = handin.get("kernel_statement") or handin["statement"]
    stmt_file.write_text(stmt_text, encoding="utf-8")
    meta = {k: v for k, v in handin.items() if k != "content_blob"}
    meta_file.write_text(json.dumps(meta, indent=2, sort_keys=True), encoding="utf-8")

    _write_github_output(
        args.github_output,
        {
            "claimed": "true",
            "handin_id": handin["id"],
            "unit_id": handin["unit_id"],
            "kind": handin["kind"],
            "kernel_mode": handin.get("kernel_mode") or handin["kind"],
            "path": handin["path"],
            "proof_sha256": handin["proof_sha256"],
            "statement_sha256": handin["statement_sha256"],
            "claim_token": handin["claim_token"],
        },
    )
    print(
        json.dumps(
            {
                "claimed": True,
                "handin": meta,
                "proof_file": str(proof_file),
                "statement_file": str(stmt_file),
                "handin_json": str(meta_file),
            },
            sort_keys=True,
        )
    )
    return 0


def cmd_run_checker(args: argparse.Namespace) -> int:
    meta: dict = {}
    if args.handin_json:
        meta = json.loads(Path(args.handin_json).read_text(encoding="utf-8"))

    proof_file = Path(args.proof_file or (Path(args.handin_json).parent / "proof.lean"))
    stmt_file = Path(args.statement_file or (Path(args.handin_json).parent / "statement.txt"))
    kind = args.kind or meta.get("kernel_mode") or meta.get("kind") or "check"
    if kind not in ("check", "refute", "reduce"):
        raise WorkerError(f"invalid kind: {kind!r}")

    imports: list[str] = []
    if args.imports:
        for item in args.imports:
            imports.extend(p for p in re.split(r"[\s,]+", item.strip()) if p)
    elif isinstance(meta.get("imports"), list):
        imports = [str(m) for m in meta["imports"]]

    proof_sha256 = hashlib.sha256(proof_file.read_bytes()).hexdigest()
    statement_sha256 = hashlib.sha256(stmt_file.read_bytes()).hexdigest()
    env = _sanitized_checker_env(imports)

    if args.local:
        repo_root = Path(args.repo_root).resolve() if args.repo_root else Path(__file__).resolve().parents[2]
        entry = repo_root / "tools" / "checker_entry.py"
        if not entry.is_file():
            raise WorkerError(f"missing checker_entry.py at {entry}")
        cmd = [sys.executable, "-I", str(entry), str(proof_file), str(stmt_file), kind, "--repo-root", str(repo_root)]
    else:
        image = args.image or os.environ.get("PBQP_CHECKER_IMAGE", "").strip()
        if not image:
            raise WorkerError("PBQP_CHECKER_IMAGE (or --image) is required in container mode")
        runtime = args.runtime or shutil.which("docker") or shutil.which("podman")
        if not runtime:
            raise WorkerError("docker or podman runtime not found on PATH")
        cmd = [
            runtime,
            "run",
            "--rm",
            "--network=none",
            "--read-only",
            "--memory=12g",
            "--cpus=2",
            "--pids-limit=512",
            "--tmpfs",
            "/tmp:rw,nosuid,nodev,size=1g",
        ]
        if "PEQUALBQP_ALLOWED_IMPORTS" in env:
            cmd.extend(["-e", f"PEQUALBQP_ALLOWED_IMPORTS={env['PEQUALBQP_ALLOWED_IMPORTS']}"])
        cmd.extend(
            [
                "--volume",
                f"{proof_file.resolve()}:/work/proof.lean:ro",
                "--volume",
                f"{stmt_file.resolve()}:/work/statement.txt:ro",
                image,
                "/work/proof.lean",
                "/work/statement.txt",
                kind,
            ]
        )

    timeout_s = args.timeout_s if args.timeout_s is not None else (3660.0 if kind == "reduce" else 1860.0)
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=timeout_s)
        verdict = _parse_verdict_stdout(proc.stdout)
        if verdict is None:
            detail = (proc.stderr or proc.stdout or f"checker exited {proc.returncode}").strip()
            verdict = _fallback_fault_verdict(kind, proof_sha256, statement_sha256, detail)
        elif (
            (proc.returncode == 0 and verdict["verdict"] != "accepted")
            or (proc.returncode == 1 and verdict["verdict"] != "rejected")
            or (proc.returncode not in (0, 1, 3))
        ):
            verdict = _fallback_fault_verdict(
                kind,
                proof_sha256,
                statement_sha256,
                f"Checker exit code {proc.returncode} disagreed with verdict {verdict['verdict']}.",
            )
    except subprocess.TimeoutExpired:
        verdict = _fallback_fault_verdict(
            kind, proof_sha256, statement_sha256, f"Checker wrapper timed out after {int(timeout_s)}s."
        )
    except OSError as exc:
        verdict = _fallback_fault_verdict(kind, proof_sha256, statement_sha256, f"Failed to invoke checker: {exc}")

    line = json.dumps(verdict, separators=(",", ":"), sort_keys=True, ensure_ascii=False)
    if args.out_verdict:
        Path(args.out_verdict).write_text(line + "\n", encoding="utf-8")
    _write_github_output(args.github_output, {"verdict": verdict["verdict"]})
    print(line)
    return 0


def cmd_report_verdict(args: argparse.Namespace) -> int:
    judge_key = os.environ.pop("PBQP_JUDGE_KEY", "")
    desk_url = args.desk_url or os.environ.get("PBQP_DESK_URL", "")
    verdict_doc = None
    if args.verdict_file:
        verdict_doc = json.loads(Path(args.verdict_file).read_text(encoding="utf-8"))
    status = args.status or (verdict_doc.get("verdict") if verdict_doc else None)
    if status not in ("accepted", "rejected", "fault", "landed"):
        raise WorkerError(f"invalid status: {status!r}")

    payload: dict[str, object] = {"handin_id": args.handin_id, "status": status}
    if args.claim_token:
        payload["claim_token"] = args.claim_token
    if verdict_doc is not None:
        payload["verdict"] = verdict_doc
    if args.landed_commit_sha:
        payload["landed_commit_sha"] = args.landed_commit_sha
    if args.landed_at is not None:
        payload["landed_at"] = int(args.landed_at)

    res = signed_desk_post(desk_url, "/judge/verdict", judge_key, payload)
    _write_github_output(
        args.github_output,
        {
            "status": res.get("status", status),
            "points": res.get("points", ""),
            "reason": res.get("reason", res.get("reason_code", "")),
        },
    )
    print(json.dumps(res, sort_keys=True))
    return 0


def _github_api_call(token: str, path: str, *, method: str = "GET", body: dict | None = None) -> tuple[int, dict | list | None]:
    if not token or not re.fullmatch(r"[A-Za-z0-9_.-]{10,4096}", token):
        raise WorkerError("GH_TOKEN is missing or malformed")
    url = f"{GITHUB_API_ORIGIN}/{path.lstrip('/')}"
    headers = {
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": USER_AGENT,
    }
    data = None
    if body is not None:
        data = json.dumps(body, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
        headers["Content-Type"] = "application/json"
    req = Request(url, data=data, headers=headers, method=method)
    req.add_unredirected_header("Authorization", f"Bearer {token}")
    opener = build_opener(_NoRedirect())
    try:
        try:
            resp = opener.open(req, timeout=30)
        except HTTPError as exc:
            resp = exc
        with resp:
            status = resp.status
            raw = resp.read(MAX_RESP_BYTES + 1)
    except (OSError, URLError, http.client.HTTPException) as exc:
        raise WorkerError(f"GitHub API {method} {path} failed: {exc}") from exc
    if len(raw) > MAX_RESP_BYTES:
        raise WorkerError(f"GitHub API response exceeded limit for {path}")
    if not raw.strip():
        parsed = None
    else:
        try:
            parsed = json.loads(raw.decode("utf-8"))
        except ValueError:
            if 200 <= status < 300:
                raise WorkerError(f"GitHub API {method} {path} returned invalid JSON") from None
            parsed = {"message": raw.decode("utf-8", errors="replace").strip()[:200]}
    return status, parsed


def _extract_gh_error(resp: object) -> str:
    if isinstance(resp, dict):
        msg = str(resp.get("message") or "").strip()
        if msg:
            return f" ({msg[:160]})"
    return ""


def _is_transient_gh_status(status: int | None) -> bool:
    return status is not None and (status in RETRYABLE_HTTP_CODES or 500 <= status < 600)


def _reconcile_landed_proof(
    token: str,
    repo: str,
    branch: str,
    path: str,
    proof_sha: str,
    *,
    retries: int = 2,
) -> tuple[str, str] | None:
    """Check whether a proof already landed on branch after a transient PATCH/PUT error."""
    contents_path = f"repos/{repo}/contents/{quote(path, safe='/')}"
    quoted_branch = quote(branch, safe="")
    for attempt in range(max(1, retries)):
        try:
            g_status, existing = _github_api_call(token, f"{contents_path}?ref={quoted_branch}")
        except (WorkerError, OSError, URLError, http.client.HTTPException):
            if attempt + 1 < retries:
                time.sleep(0.5 * (attempt + 1))
                continue
            return None
        if g_status == 404:
            return None
        if _is_transient_gh_status(g_status):
            if attempt + 1 < retries:
                time.sleep(0.5 * (attempt + 1))
                continue
            return None
        if g_status == 200 and isinstance(existing, dict):
            raw_b64 = existing.get("content", "")
            existing_bytes = base64.b64decode("".join(raw_b64.splitlines()), validate=True)
            if hashlib.sha256(existing_bytes).hexdigest() != proof_sha:
                return "", "path_already_exists"
            for c_attempt in range(max(1, retries)):
                try:
                    c_status, commits = _github_api_call(
                        token,
                        f"repos/{repo}/commits?path={quote(path, safe='')}&sha={quoted_branch}&per_page=1",
                    )
                except (WorkerError, OSError, URLError, http.client.HTTPException):
                    if c_attempt + 1 < retries:
                        time.sleep(0.5 * (c_attempt + 1))
                        continue
                    raise
                if c_status == 200 and isinstance(commits, list) and commits:
                    actual_sha = str(commits[0].get("sha", ""))
                    if SHA40_RE.fullmatch(actual_sha):
                        return actual_sha, "idempotent_existing"
                if _is_transient_gh_status(c_status) and c_attempt + 1 < retries:
                    time.sleep(0.5 * (c_attempt + 1))
                    continue
                break
            raise WorkerError("unable to locate commit SHA for already-landed proof bytes")
        raise WorkerError(f"GitHub Contents API GET returned HTTP {g_status}{_extract_gh_error(existing)}")
    return None


def _land_via_attested_ff(
    token: str,
    attest_token: str,
    repo: str,
    branch: str,
    path: str,
    proof_bytes: bytes,
    message: str,
    hid: str,
    unit_id: str,
) -> tuple[str, str]:
    """Create a single-file commit via Git Data API, attest PEqualBQP / Lean kernel, and fast-forward branch."""
    ref_path = f"repos/{repo}/git/ref/heads/{quote(branch, safe='')}"
    patch_ref_path = f"repos/{repo}/git/refs/heads/{quote(branch, safe='')}"
    contents_path = f"repos/{repo}/contents/{quote(path, safe='/')}"
    proof_sha = hashlib.sha256(proof_bytes).hexdigest()

    for attempt in range(3):
        if attempt > 0:
            g_status, existing = _github_api_call(token, f"{contents_path}?ref={quote(branch, safe='')}")
            if g_status == 200 and isinstance(existing, dict):
                raw_b64 = existing.get("content", "")
                existing_bytes = base64.b64decode("".join(raw_b64.splitlines()), validate=True)
                if hashlib.sha256(existing_bytes).hexdigest() != proof_sha:
                    return "", "path_already_exists"
                c_status, commits = _github_api_call(
                    token, f"repos/{repo}/commits?path={quote(path, safe='')}&sha={quote(branch, safe='')}&per_page=1"
                )
                if c_status == 200 and isinstance(commits, list) and commits:
                    return str(commits[0].get("sha", "")), "idempotent_existing"
            elif g_status != 404:
                raise WorkerError(f"GitHub Contents API GET returned HTTP {g_status}{_extract_gh_error(existing)}")

        r_status, ref_obj = _github_api_call(token, ref_path)
        if r_status != 200 or not isinstance(ref_obj, dict):
            raise WorkerError(f"GitHub Git Ref GET returned HTTP {r_status}{_extract_gh_error(ref_obj)}")
        parent_sha = str((ref_obj.get("object") or {}).get("sha") or "")
        if not SHA40_RE.fullmatch(parent_sha):
            raise WorkerError(f"invalid parent commit SHA from ref: {parent_sha!r}")

        pc_status, parent_commit = _github_api_call(token, f"repos/{repo}/git/commits/{parent_sha}")
        if pc_status != 200 or not isinstance(parent_commit, dict):
            raise WorkerError(f"GitHub Git Commit GET returned HTTP {pc_status}{_extract_gh_error(parent_commit)}")
        base_tree_sha = str((parent_commit.get("tree") or {}).get("sha") or "")
        if not SHA40_RE.fullmatch(base_tree_sha):
            raise WorkerError(f"invalid base tree SHA from parent commit: {base_tree_sha!r}")

        b_status, blob_obj = _github_api_call(
            token,
            f"repos/{repo}/git/blobs",
            method="POST",
            body={"content": base64.b64encode(proof_bytes).decode("ascii"), "encoding": "base64"},
        )
        if b_status not in (200, 201) or not isinstance(blob_obj, dict):
            raise WorkerError(f"GitHub Git Blob POST returned HTTP {b_status}{_extract_gh_error(blob_obj)}")
        blob_sha = str(blob_obj.get("sha") or "")
        if not SHA40_RE.fullmatch(blob_sha):
            raise WorkerError(f"invalid blob SHA from GitHub: {blob_sha!r}")

        t_status, tree_obj = _github_api_call(
            token,
            f"repos/{repo}/git/trees",
            method="POST",
            body={
                "base_tree": base_tree_sha,
                "tree": [{"path": path, "mode": "100644", "type": "blob", "sha": blob_sha}],
            },
        )
        if t_status not in (200, 201) or not isinstance(tree_obj, dict):
            raise WorkerError(f"GitHub Git Tree POST returned HTTP {t_status}{_extract_gh_error(tree_obj)}")
        tree_sha = str(tree_obj.get("sha") or "")
        if not SHA40_RE.fullmatch(tree_sha):
            raise WorkerError(f"invalid tree SHA from GitHub: {tree_sha!r}")

        c_status, commit_obj = _github_api_call(
            token,
            f"repos/{repo}/git/commits",
            method="POST",
            body={"message": message, "tree": tree_sha, "parents": [parent_sha]},
        )
        if c_status not in (200, 201) or not isinstance(commit_obj, dict):
            raise WorkerError(f"GitHub Git Commit POST returned HTTP {c_status}{_extract_gh_error(commit_obj)}")
        commit_sha = str(commit_obj.get("sha") or "")
        if not SHA40_RE.fullmatch(commit_sha):
            raise WorkerError(f"invalid commit SHA from GitHub: {commit_sha!r}")

        st_status, st_resp = _github_api_call(
            attest_token,
            f"repos/{repo}/statuses/{commit_sha}",
            method="POST",
            body={
                "state": "success",
                "context": "PEqualBQP / Lean kernel",
                "description": f"ACCEPTED · {unit_id} · {hid}"[:140],
            },
        )
        if st_status not in (200, 201):
            raise WorkerError(f"GitHub Commit Status POST returned HTTP {st_status}{_extract_gh_error(st_resp)}")

        patch_err: Exception | None = None
        p_status: int | None = None
        p_resp: object = None
        try:
            p_status, p_resp = _github_api_call(
                token,
                patch_ref_path,
                method="PATCH",
                body={"sha": commit_sha, "force": False},
            )
        except (WorkerError, OSError, URLError, http.client.HTTPException) as exc:
            patch_err = exc

        if patch_err is None and p_status == 200:
            return commit_sha, "attested_ff"

        if patch_err is not None or _is_transient_gh_status(p_status):
            reconciled = _reconcile_landed_proof(token, repo, branch, path, proof_sha)
            if reconciled is not None:
                return reconciled
            if attempt < 2:
                time.sleep(0.5 * (attempt + 1))
                continue
            if patch_err is not None:
                if isinstance(patch_err, WorkerError):
                    raise patch_err
                raise WorkerError(f"GitHub Git Ref PATCH failed: {patch_err}") from patch_err
            raise WorkerError(f"GitHub Git Ref PATCH returned HTTP {p_status}{_extract_gh_error(p_resp)}")

        if p_status in (409, 422) and attempt < 2:
            time.sleep(0.5 * (attempt + 1))
            continue
        raise WorkerError(f"GitHub Git Ref PATCH returned HTTP {p_status}{_extract_gh_error(p_resp)}")

    raise WorkerError("exceeded fast-forward retries while landing verified proof")


def cmd_land(args: argparse.Namespace) -> int:
    handin = json.loads(Path(args.handin_json).read_text(encoding="utf-8"))
    verdict = json.loads(Path(args.verdict_file).read_text(encoding="utf-8"))
    proof_bytes = Path(args.proof_file).read_bytes()

    hid = handin.get("id", "")
    path = handin.get("path", "")
    unit_id = handin.get("unit_id", "")
    if not HANDIN_ID_RE.fullmatch(hid):
        raise WorkerError("invalid handin id")
    if not PROOF_PATH_RE.fullmatch(path):
        raise WorkerError("refusing to land non-Outside proof path")
    proof_sha = hashlib.sha256(proof_bytes).hexdigest()
    if proof_sha != handin.get("proof_sha256"):
        raise WorkerError("proof file SHA-256 disagrees with handin metadata")
    if verdict.get("schema") != "pbqp-verdict/1" or verdict.get("verdict") != "accepted":
        raise WorkerError("refusing to land unaccepted verdict")
    if verdict.get("proof_sha256") != proof_sha:
        raise WorkerError("verdict proof_sha256 disagrees with proof file")

    landed_at = int(time.time())
    if args.dry_run_land:
        if args.dry_run_sha:
            if not SHA40_RE.fullmatch(args.dry_run_sha):
                raise WorkerError("invalid --dry-run-sha")
            commit_sha = args.dry_run_sha
        else:
            commit_sha = hashlib.sha1(f"dry-run-land:{hid}:{proof_sha}".encode("utf-8")).hexdigest()
        mode = "dry_run"
    else:
        token = os.environ.pop("GH_TOKEN", "")
        attest_token = os.environ.pop("ATTEST_TOKEN", "").strip()
        repo = args.repo or os.environ.get("GITHUB_REPOSITORY", "")
        branch = args.branch or "main"
        if not REPO_RE.fullmatch(repo):
            raise WorkerError("GITHUB_REPOSITORY must be owner/name")
        if not BRANCH_RE.fullmatch(branch) or ".." in branch:
            raise WorkerError("invalid target branch")

        def _handle_conflict() -> int:
            desk_res_inner = None
            if not args.no_report_desk:
                judge_key_inner = os.environ.pop("PBQP_JUDGE_KEY", "")
                desk_url_inner = args.desk_url or os.environ.get("PBQP_DESK_URL", "")
                kind_inner = handin.get("kernel_mode") or verdict.get("kind") or handin.get("kind") or "check"
                stmt_sha_inner = handin.get("statement_sha256") or verdict.get("statement_sha256") or ""
                conflict_verdict = _build_verdict_doc(
                    verdict="rejected",
                    kind=kind_inner,
                    proof_sha256=proof_sha,
                    statement_sha256=stmt_sha_inner,
                    reason_code="path_already_exists",
                    fact=f"Proof path {path} already exists on {branch} with different bytes (superseded before landing).",
                    fix="Verify whether the unit is still open or submit against an unclaimed reduction slot.",
                )
                rej_payload: dict[str, object] = {
                    "handin_id": hid,
                    "status": "rejected",
                    "verdict": conflict_verdict,
                }
                if handin.get("claim_token"):
                    rej_payload["claim_token"] = handin["claim_token"]
                desk_res_inner = _post_desk_verdict(desk_url_inner, judge_key_inner, rej_payload)
            out = {"landed": False, "reason": "path_already_exists", "handin_id": hid, "path": path}
            if desk_res_inner is not None:
                out["desk"] = desk_res_inner
            _write_github_output(args.github_output, {"landed": "false", "commit_sha": ""})
            print(json.dumps(out, sort_keys=True))
            return 0

        quoted_path = quote(path, safe="/")
        contents_path = f"repos/{repo}/contents/{quoted_path}"
        get_status, existing = _github_api_call(token, f"{contents_path}?ref={quote(branch, safe='')}")
        if get_status == 200 and isinstance(existing, dict):
            raw_b64 = existing.get("content", "")
            existing_bytes = base64.b64decode("".join(raw_b64.splitlines()), validate=True)
            if hashlib.sha256(existing_bytes).hexdigest() != proof_sha:
                return _handle_conflict()
            c_status, commits = _github_api_call(
                token, f"repos/{repo}/commits?path={quote(path, safe='')}&sha={quote(branch, safe='')}&per_page=1"
            )
            if c_status != 200 or not isinstance(commits, list) or not commits:
                raise WorkerError("unable to locate commit SHA for already-landed proof bytes")
            commit_sha = commits[0].get("sha", "")
            mode = "idempotent_existing"
        elif get_status == 404:
            commit_msg = f"Land verified proof {unit_id} ({hid})"
            if attest_token:
                commit_sha, mode = _land_via_attested_ff(
                    token=token,
                    attest_token=attest_token,
                    repo=repo,
                    branch=branch,
                    path=path,
                    proof_bytes=proof_bytes,
                    message=commit_msg,
                    hid=hid,
                    unit_id=unit_id,
                )
                if mode == "path_already_exists":
                    return _handle_conflict()
            else:
                put_body = {
                    "message": commit_msg,
                    "content": base64.b64encode(proof_bytes).decode("ascii"),
                    "branch": branch,
                }
                put_err: Exception | None = None
                put_status: int | None = None
                put_resp: object = None
                try:
                    put_status, put_resp = _github_api_call(token, contents_path, method="PUT", body=put_body)
                except (WorkerError, OSError, URLError, http.client.HTTPException) as exc:
                    put_err = exc
                if put_err is not None or _is_transient_gh_status(put_status):
                    reconciled = _reconcile_landed_proof(token, repo, branch, path, proof_sha)
                    if reconciled is not None:
                        commit_sha, mode = reconciled
                        if mode == "path_already_exists":
                            return _handle_conflict()
                    else:
                        if put_err is not None:
                            if isinstance(put_err, WorkerError):
                                raise put_err
                            raise WorkerError(f"GitHub Contents API PUT failed: {put_err}") from put_err
                        raise WorkerError(f"GitHub Contents API PUT returned HTTP {put_status}{_extract_gh_error(put_resp)}")
                elif put_status not in (200, 201) or not isinstance(put_resp, dict):
                    raise WorkerError(f"GitHub Contents API PUT returned HTTP {put_status}{_extract_gh_error(put_resp)}")
                else:
                    commit_sha = (put_resp.get("commit") or {}).get("sha", "")
                    mode = "contents_api"
        else:
            raise WorkerError(f"GitHub Contents API GET returned HTTP {get_status}{_extract_gh_error(existing)}")

        if not SHA40_RE.fullmatch(commit_sha):
            raise WorkerError(f"invalid landed commit SHA from GitHub: {commit_sha!r}")

    desk_res = None
    if not args.no_report_desk:
        judge_key = os.environ.pop("PBQP_JUDGE_KEY", "")
        desk_url = args.desk_url or os.environ.get("PBQP_DESK_URL", "")
        land_payload: dict[str, object] = {
            "handin_id": hid,
            "status": "landed",
            "landed_commit_sha": commit_sha,
            "landed_at": landed_at,
        }
        if handin.get("claim_token"):
            land_payload["claim_token"] = handin["claim_token"]
        desk_res = _post_desk_verdict(desk_url, judge_key, land_payload)

    _write_github_output(args.github_output, {"landed": "true", "commit_sha": commit_sha})
    print(
        json.dumps(
            {
                "landed": True,
                "mode": mode,
                "handin_id": hid,
                "unit_id": unit_id,
                "path": path,
                "commit_sha": commit_sha,
                "desk": desk_res,
            },
            sort_keys=True,
        )
    )
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_claim = sub.add_parser("claim", help="Claim at most one queued hand-in from Desk")
    p_claim.add_argument("--desk-url", default="")
    p_claim.add_argument("--worker-id", default="")
    p_claim.add_argument("--lease-s", type=int, default=4800)
    p_claim.add_argument("--out-dir", required=True)
    p_claim.add_argument("--github-output", default=os.environ.get("GITHUB_OUTPUT", ""))

    p_chk = sub.add_parser("run-checker", help="Run pinned checker OCI image or local checker_entry.py")
    p_chk.add_argument("--handin-json", default="")
    p_chk.add_argument("--proof-file", default="")
    p_chk.add_argument("--statement-file", default="")
    p_chk.add_argument("--kind", default="")
    p_chk.add_argument("--imports", action="append", default=[])
    p_chk.add_argument("--image", default="")
    p_chk.add_argument("--runtime", choices=["docker", "podman"], default=None)
    p_chk.add_argument("--local", action="store_true")
    p_chk.add_argument("--repo-root", default="")
    p_chk.add_argument("--timeout-s", type=float, default=None)
    p_chk.add_argument("--out-verdict", default="")
    p_chk.add_argument("--github-output", default=os.environ.get("GITHUB_OUTPUT", ""))

    p_rep = sub.add_parser("report-verdict", help="Post verdict to Desk /desk/judge/verdict")
    p_rep.add_argument("--desk-url", default="")
    p_rep.add_argument("--handin-id", required=True)
    p_rep.add_argument("--claim-token", default="")
    p_rep.add_argument("--verdict-file", default="")
    p_rep.add_argument("--status", default="")
    p_rep.add_argument("--landed-commit-sha", default="")
    p_rep.add_argument("--landed-at", type=int, default=None)
    p_rep.add_argument("--github-output", default=os.environ.get("GITHUB_OUTPUT", ""))

    p_land = sub.add_parser("land", help="Land accepted proof directly on main and settle Desk")
    p_land.add_argument("--handin-json", required=True)
    p_land.add_argument("--proof-file", required=True)
    p_land.add_argument("--verdict-file", required=True)
    p_land.add_argument("--desk-url", default="")
    p_land.add_argument("--repo", default="")
    p_land.add_argument("--branch", default="main")
    p_land.add_argument("--dry-run-land", action="store_true")
    p_land.add_argument("--dry-run-sha", default="")
    p_land.add_argument("--no-report-desk", action="store_true")
    p_land.add_argument("--github-output", default=os.environ.get("GITHUB_OUTPUT", ""))

    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    try:
        if args.cmd == "claim":
            return cmd_claim(args)
        if args.cmd == "run-checker":
            return cmd_run_checker(args)
        if args.cmd == "report-verdict":
            return cmd_report_verdict(args)
        if args.cmd == "land":
            return cmd_land(args)
        raise WorkerError(f"unknown command: {args.cmd}")
    except WorkerError as exc:
        print(f"ERROR: judge_worker: {exc}", file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
