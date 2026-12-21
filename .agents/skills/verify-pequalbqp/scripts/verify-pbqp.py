#!/usr/bin/env python3
"""Isolated launch, doctor, CLI runner, public/hand-in E2E checks, and cleanup for PEqualBQP."""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import hmac
import json
import os
from pathlib import Path
import secrets
import shutil
import signal
import socket
import sqlite3
import subprocess
import sys
import time
import urllib.error
import urllib.request

REPO_ROOT = Path(__file__).resolve().parents[4]
STATE_PREFIX = Path("/tmp")
EVIDENCE_ROOT = Path("/tmp/pbqp-verify-evidence")
MIN_SEED_UNITS = 61


def runtime_dir(run_id: str) -> Path:
    return STATE_PREFIX / f"pbqp-verify-{run_id}"


def state_path(run_id: str) -> Path:
    return runtime_dir(run_id) / "state.json"


def secrets_path(run_id: str) -> Path:
    return runtime_dir(run_id) / "secrets.json"


def pick_free_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return int(s.getsockname()[1])


def git_head() -> str:
    try:
        return subprocess.check_output(
            ["git", "rev-parse", "--short", "HEAD"],
            cwd=REPO_ROOT,
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
    except Exception:
        return "unknown"


def http_request(
    url: str,
    method: str = "GET",
    payload: dict | None = None,
    *,
    headers: dict[str, str] | None = None,
    hmac_key: bytes | None = None,
    timeout: float = 10.0,
) -> tuple[int, dict[str, str], bytes]:
    raw_body = (
        json.dumps(payload, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
        if payload is not None
        else None
    )
    req_headers = {"User-Agent": "PEqualBQP-Verify-Helper/1"}
    if raw_body is not None:
        req_headers["Content-Type"] = "application/json"
    if hmac_key is not None:
        stamp = str(int(time.time()))
        sig = hmac.new(hmac_key, stamp.encode("ascii") + b"." + (raw_body or b""), hashlib.sha256).hexdigest()
        req_headers["X-PBQP-Timestamp"] = stamp
        req_headers["X-PBQP-Signature"] = f"sha256={sig}"
    if headers:
        req_headers.update(headers)
    req = urllib.request.Request(url, data=raw_body, headers=req_headers, method=method)
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    try:
        with opener.open(req, timeout=timeout) as resp:
            return resp.status, {k.lower(): v for k, v in resp.headers.items()}, resp.read()
    except urllib.error.HTTPError as exc:
        return exc.code, {k.lower(): v for k, v in exc.headers.items()}, exc.read()


def pid_alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
        return True
    except OSError:
        return False


def port_owner_pids(port: int) -> list[int]:
    try:
        out = subprocess.check_output(
            ["lsof", "-nP", f"-iTCP:{port}", "-sTCP:LISTEN", "-t"],
            text=True,
            stderr=subprocess.DEVNULL,
        )
        return [int(line.strip()) for line in out.splitlines() if line.strip().isdigit()]
    except Exception:
        return []


def terminate_pid(pid: int, timeout_s: float = 8.0) -> bool:
    if not pid_alive(pid):
        return True
    try:
        os.kill(pid, signal.SIGTERM)
    except OSError:
        return True
    deadline = time.monotonic() + timeout_s
    while time.monotonic() < deadline:
        if not pid_alive(pid):
            return True
        time.sleep(0.15)
    try:
        os.kill(pid, signal.SIGKILL)
    except OSError:
        return True
    time.sleep(0.15)
    return not pid_alive(pid)


def _write_private_json(path: Path, data: dict) -> None:
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)
        f.write("\n")
    os.replace(tmp, path)


def _table_counts(db_file: Path) -> dict[str, int]:
    conn = sqlite3.connect(str(db_file), timeout=5.0)
    try:
        conn.execute("PRAGMA query_only=ON")
        out: dict[str, int] = {}
        for tbl in ("leases", "handins", "contributions", "papercuts", "milestones", "notes", "forecasts"):
            exists = conn.execute(
                "SELECT 1 FROM sqlite_master WHERE type='table' AND name=?", (tbl,)
            ).fetchone()
            out[tbl] = int(conn.execute(f"SELECT COUNT(*) FROM {tbl}").fetchone()[0]) if exists else 0
        return out
    finally:
        conn.close()


def _origin_key(origin: str) -> str:
    return hashlib.sha256(origin.encode("ascii")).hexdigest()[:24]


def _cli_env(st: dict, *, allow_container: bool = False, agent: str | None = None) -> dict[str, str]:
    env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "HOME": st["runtime_dir"],
        "PBQP_CONFIG_DIR": st["config_dir"],
        "PBQP_DESK_URL": st["base_url"],
        "LANG": os.environ.get("LANG", "C.UTF-8"),
        "LC_ALL": os.environ.get("LC_ALL", "C.UTF-8"),
    }
    if not allow_container:
        env["PBQP_CONTAINER_RUNTIME"] = "none"
    if agent:
        env["PBQP_AGENT"] = agent
    return env


def _run_pbqp(
    st: dict,
    cli_args: list[str],
    *,
    allow_container: bool = False,
    agent: str | None = None,
    timeout: float = 30.0,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, st["pyz_path"], *cli_args],
        cwd=st["runtime_dir"],
        env=_cli_env(st, allow_container=allow_container, agent=agent),
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def _resolve_server_python() -> str:
    """Return a Python >= 3.10 executable for running desk.server (which uses PEP 604 unions)."""
    if sys.version_info >= (3, 10):
        return sys.executable
    candidates = [
        shutil.which(name)
        for name in ("python3.13", "python3.12", "python3.11", "python3.10")
    ] + [
        "/opt/homebrew/bin/python3.12",
        "/opt/homebrew/bin/python3.11",
        "/opt/homebrew/bin/python3",
        "/usr/local/bin/python3",
    ]
    for cand in candidates:
        if not cand or not Path(cand).is_file():
            continue
        try:
            ver = subprocess.check_output(
                [cand, "-c", "import sys; print(sys.version_info[0], sys.version_info[1])"],
                text=True,
                stderr=subprocess.DEVNULL,
                timeout=3,
            ).strip()
            parts = ver.split()
            if len(parts) == 2 and (int(parts[0]), int(parts[1])) >= (3, 10):
                return cand
        except Exception:
            continue
    raise RuntimeError(
        "PEqualBQP Desk requires Python >= 3.10 (current interpreter is "
        f"{sys.version_info.major}.{sys.version_info.minor}); install Python 3.10+ or invoke with python3.12."
    )


def _serve_process_code() -> str:
    return "\n".join(
        [
            "import json, os, pathlib, socketserver, sys",
            "sys.path.insert(0, os.environ['PBQP_VERIFY_REPO_ROOT'])",
            "from wsgiref.simple_server import WSGIServer, WSGIRequestHandler, make_server",
            "import desk.server as ds",
            "",
            "class ThreadedWSGI(socketserver.ThreadingMixIn, WSGIServer):",
            "    daemon_threads = True",
            "    allow_reuse_address = True",
            "",
            "class QuietHandler(WSGIRequestHandler):",
            "    def log_message(self, fmt, *a):",
            "        sys.stderr.write(f'{self.address_string()} - {fmt % a}\\n')",
            "        sys.stderr.flush()",
            "",
            "app = ds.configured()",
            "mock_path = os.environ.get('PBQP_VERIFY_MOCK_GIST_FILE', '').strip()",
            "if mock_path:",
            "    def _mock_gist_fetcher(gist_id):",
            "        p = pathlib.Path(mock_path)",
            "        store = json.loads(p.read_text(encoding='utf-8')) if p.is_file() else {}",
            "        if gist_id not in store:",
            "            from desk import auth",
            "            raise auth.AuthError(502, 'github_request_failed')",
            "        return store[gist_id]",
            "    app.gist_fetcher = _mock_gist_fetcher",
            "",
            "os.umask(0o077)",
            "srv = make_server('127.0.0.1', int(os.environ['PORT']), app, server_class=ThreadedWSGI, handler_class=QuietHandler)",
            "srv.serve_forever()",
        ]
    )


def cmd_launch(args: argparse.Namespace) -> int:
    run_id = args.run_id or f"{datetime.now(timezone.utc).strftime('%Y%m%d-%H%M%S')}-{secrets.token_hex(2)}"
    rt = runtime_dir(run_id)
    if state_path(run_id).exists():
        print(f"ERROR: run-id {run_id} already exists at {rt}; choose another or run cleanup", file=sys.stderr)
        return 2

    port = args.port or pick_free_port()
    if port_owner_pids(port):
        print(f"ERROR: port 127.0.0.1:{port} is already in use; refusing to collide", file=sys.stderr)
        return 2

    ev_dir = Path(args.evidence_dir) if args.evidence_dir else (EVIDENCE_ROOT / run_id)
    os.umask(0o077)
    rt.mkdir(mode=0o700, parents=True, exist_ok=True)
    os.chmod(rt, 0o700)
    cfg_dir = rt / "pbqp-config"
    cfg_dir.mkdir(mode=0o700, parents=True, exist_ok=True)
    os.chmod(cfg_dir, 0o700)
    ev_dir.mkdir(parents=True, exist_ok=True)

    receipt_key = secrets.token_hex(32)
    judge_key = secrets.token_hex(32)
    fleet_key = secrets.token_hex(32)
    _write_private_json(
        secrets_path(run_id),
        {
            "receipt_key": receipt_key,
            "judge_key": judge_key,
            "fleet_key": fleet_key,
        },
    )

    db_path = rt / "season-1.sqlite"
    log_path = rt / "server.log"
    mock_gist_file = rt / "mock-gists.json"
    if args.mock_github_gist:
        _write_private_json(mock_gist_file, {})

    srv_env = os.environ.copy()
    srv_env["PBQP_DESK_DB"] = str(db_path)
    srv_env["PBQP_VERIFY_REPO_ROOT"] = str(REPO_ROOT)
    srv_env["PBQP_GITHUB_CLIENT_ID"] = "pbqp-verify-local-client"
    srv_env["PBQP_DESK_RECEIPT_KEY"] = receipt_key
    srv_env["PBQP_JUDGE_KEY"] = judge_key
    srv_env["PBQP_FLEET_KEY"] = fleet_key
    srv_env["PBQP_OPEN_INTAKE"] = "0" if args.paused_intake else "1"
    srv_env["PBQP_FAIRNESS_POLICY"] = "1"
    srv_env["PORT"] = str(port)
    srv_env["PYTHONDONTWRITEBYTECODE"] = "1"
    if args.mock_github_gist:
        srv_env["PBQP_VERIFY_MOCK_GIST_FILE"] = str(mock_gist_file)
    else:
        srv_env.pop("PBQP_VERIFY_MOCK_GIST_FILE", None)

    try:
        server_python = _resolve_server_python()
    except RuntimeError as exc:
        shutil.rmtree(rt, ignore_errors=True)
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    log_file = open(log_path, "wb")
    proc = subprocess.Popen(
        [server_python, "-IBc", _serve_process_code()],
        cwd=REPO_ROOT,
        env=srv_env,
        stdout=log_file,
        stderr=subprocess.STDOUT,
        start_new_session=True,
    )
    log_file.close()

    base_url = f"http://127.0.0.1:{port}"
    pyz_path = rt / "pbqp.pyz"
    pyz_sha = ""
    deadline = time.monotonic() + args.timeout
    ready = False
    last_err = ""

    while time.monotonic() < deadline:
        if proc.poll() is not None:
            last_err = f"server exited early with code {proc.returncode}"
            break
        try:
            s_code, _, s_body = http_request(f"{base_url}/desk/stats", timeout=2.0)
            h_code, _, h_body = http_request(f"{base_url}/desk/head", timeout=2.0)
            r_code, r_hdrs, r_body = http_request(f"{base_url}/?lang=zh", timeout=2.0)
            v_code, _, v_body = http_request(f"{base_url}/pbqp/version.json", timeout=2.0)
            if s_code == 200 and h_code == 200 and r_code == 200 and v_code == 200:
                s_json = json.loads(s_body)
                h_json = json.loads(h_body)
                v_json = json.loads(v_body)
                units_n = int(h_json.get("counters", {}).get("units_total", 0))
                if (
                    s_json.get("schema") == "pbqp-stats/1"
                    and s_json.get("season") == 1
                    and units_n >= MIN_SEED_UNITS
                    and "text/html" in r_hdrs.get("content-type", "")
                    and b"PEqualBQP" in r_body
                    and v_json.get("schema") == "pbqp-cli-version/1"
                ):
                    p_code, _, p_body = http_request(f"{base_url}/pbqp/pbqp.pyz", timeout=5.0)
                    actual_sha = hashlib.sha256(p_body).hexdigest()
                    if p_code == 200 and actual_sha == v_json.get("sha256") and len(p_body) == int(v_json.get("bytes", -1)):
                        pyz_path.write_bytes(p_body)
                        pyz_path.chmod(0o755)
                        pyz_sha = actual_sha
                        ready = True
                        break
                    last_err = f"pbqp.pyz digest/size mismatch (http={p_code})"
                else:
                    last_err = f"waiting for usable seed state (units={units_n}, stats={s_code}, root={r_code})"
        except Exception as exc:
            last_err = str(exc)
        time.sleep(0.25)

    if not ready:
        terminate_pid(proc.pid)
        tail = log_path.read_text(encoding="utf-8", errors="replace")[-2000:] if log_path.exists() else ""
        shutil.rmtree(rt, ignore_errors=True)
        print(f"ERROR: PEqualBQP Desk failed readiness check: {last_err}", file=sys.stderr)
        if tail:
            print("--- server.log tail ---\n" + tail, file=sys.stderr)
        return 1

    state = {
        "run_id": run_id,
        "pid": proc.pid,
        "port": port,
        "base_url": base_url,
        "runtime_dir": str(rt),
        "db_path": str(db_path),
        "config_dir": str(cfg_dir),
        "pyz_path": str(pyz_path),
        "pyz_sha256": pyz_sha,
        "log_path": str(log_path),
        "evidence_dir": str(ev_dir),
        "git_head": git_head(),
        "open_intake": not bool(args.paused_intake),
        "mock_github_gist": bool(args.mock_github_gist),
        "mock_gist_file": str(mock_gist_file) if args.mock_github_gist else None,
        "started_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }
    _write_private_json(state_path(run_id), state)
    print(json.dumps(state, indent=2))
    return 0


def load_state(run_id: str) -> dict:
    sp = state_path(run_id)
    if not sp.is_file():
        raise FileNotFoundError(f"no state file for run-id {run_id} at {sp}")
    return json.loads(sp.read_text(encoding="utf-8"))


def cmd_doctor(args: argparse.Namespace) -> int:
    try:
        st = load_state(args.run_id)
    except Exception as exc:
        print(f"FAIL  state           {exc}", file=sys.stderr)
        return 1

    checks: list[tuple[str, bool, str]] = []
    pid = int(st["pid"])
    port = int(st["port"])
    base_url = st["base_url"]
    db_file = Path(st["db_path"])
    pyz_file = Path(st["pyz_path"])

    checks.append(("pid-alive", pid_alive(pid), f"pid={pid}"))
    owners = port_owner_pids(port)
    checks.append(("port-owner", pid in owners, f"port={port}, owners={owners}"))
    checks.append(("disposable-db", db_file.is_file() and str(db_file).startswith("/tmp/pbqp-verify-"), str(db_file)))

    cur_head = git_head()
    checks.append(("git-head", cur_head == st.get("git_head"), f"launched={st.get('git_head')}, current={cur_head}"))

    try:
        code, _, body = http_request(f"{base_url}/desk/head", timeout=4.0)
        data = json.loads(body)
        units_n = int(data.get("counters", {}).get("units_total", 0))
        join_open = data.get("join_open")
        ok = (
            code == 200
            and data.get("schema") == "pbqp-head/1"
            and units_n >= MIN_SEED_UNITS
            and join_open is bool(st.get("open_intake"))
        )
        checks.append(("desk-head", ok, f"HTTP {code}, units={units_n}, join_open={join_open}"))
    except Exception as exc:
        checks.append(("desk-head", False, str(exc)))

    try:
        code, hdrs, body = http_request(f"{base_url}/?lang=zh", timeout=4.0)
        checks.append(
            ("ui-shell", code == 200 and "text/html" in hdrs.get("content-type", "") and b"PEqualBQP" in body, f"HTTP {code}")
        )
    except Exception as exc:
        checks.append(("ui-shell", False, str(exc)))

    try:
        code, _, body = http_request(f"{base_url}/pbqp/version.json", timeout=4.0)
        v_json = json.loads(body)
        local_sha = hashlib.sha256(pyz_file.read_bytes()).hexdigest() if pyz_file.is_file() else ""
        ok = code == 200 and bool(local_sha) and local_sha == v_json.get("sha256") == st.get("pyz_sha256")
        checks.append(("pyz-integrity", ok, f"sha256={local_sha[:16]}"))
    except Exception as exc:
        checks.append(("pyz-integrity", False, str(exc)))

    failed = 0
    for name, ok, detail in checks:
        print(f"{'PASS' if ok else 'FAIL':4s}  {name:14s}  {detail}")
        if not ok:
            failed += 1
    return 1 if failed else 0


def cmd_cli(args: argparse.Namespace) -> int:
    st = load_state(args.run_id)
    cli_args = list(args.pbqp_args)
    if cli_args and cli_args[0] == "--":
        cli_args = cli_args[1:]
    if not cli_args:
        print("ERROR: pass pbqp arguments after -- (example: cli --run-id verify-01 -- status)", file=sys.stderr)
        return 2
    proc = _run_pbqp(st, cli_args, allow_container=args.allow_container, agent=args.agent, timeout=args.timeout)
    if proc.stdout:
        sys.stdout.write(proc.stdout)
    if proc.stderr:
        sys.stderr.write(proc.stderr)
    return int(proc.returncode)


def cmd_public_check(args: argparse.Namespace) -> int:
    st = load_state(args.run_id)
    base = st["base_url"]
    db_file = Path(st["db_path"])
    ev_dir = Path(st["evidence_dir"])
    ev_dir.mkdir(parents=True, exist_ok=True)

    before_counts = _table_counts(db_file)
    report: dict = {"run_id": args.run_id, "base_url": base, "checks": {}}

    endpoints = (
        ("/desk/head", "application/json"),
        ("/desk/stats", "application/json"),
        ("/desk/units", "application/json"),
        ("/desk/leaderboard", "application/json"),
        ("/desk/models", "application/json"),
        ("/desk/handins", "application/json"),
        ("/desk/doctrine.json", "application/json"),
        ("/pbqp/version.json", "application/json"),
        ("/pbqp/install.sh", "text/x-shellscript"),
        ("/pbqp/pbqp.pyz", "application/octet-stream"),
        ("/join.txt", "text/plain"),
        ("/swarm.txt", "text/plain"),
        ("/feed.atom", "atom+xml"),
        ("/robots.txt", "text/plain"),
        ("/sitemap.xml", "application/xml"),
    )
    for ep, expected_ct in endpoints:
        code, hdrs, body = http_request(f"{base}{ep}", timeout=6.0)
        ct = hdrs.get("content-type", "")
        ok = code == 200 and expected_ct in ct and len(body) > 0
        if ep == "/join.txt" and st.get("open_intake"):
            ok = ok and b"zero Docker" in body and b"pbqp setup" in body
        if ep == "/pbqp/install.sh":
            ok = ok and st["pyz_sha256"].encode("ascii") in body
        report["checks"][f"http:{ep}"] = {"ok": ok, "status": code, "content_type": ct, "bytes": len(body)}

    # CLI read-only + zero-Docker + Ed25519 doctrine + static guard + papercut --dry-run
    p_ver = _run_pbqp(st, ["version", "--json"])
    ver_json = json.loads(p_ver.stdout) if p_ver.stdout.strip().startswith("{") else {}
    report["checks"]["cli:version"] = {
        "ok": p_ver.returncode == 0 and ver_json.get("ok") is True and bool(ver_json.get("data", {}).get("build_hash")),
        "exit": p_ver.returncode,
        "build_hash": ver_json.get("data", {}).get("build_hash"),
    }

    p_setup = _run_pbqp(st, ["setup", "--json"])
    setup_json = json.loads(p_setup.stdout) if p_setup.stdout.strip().startswith("{") else {}
    report["checks"]["cli:setup-remote-only"] = {
        "ok": p_setup.returncode == 0 and setup_json.get("ok") is True and setup_json.get("data", {}).get("mode") == "remote-only",
        "exit": p_setup.returncode,
        "mode": setup_json.get("data", {}).get("mode"),
    }

    p_doc = _run_pbqp(st, ["doctrine", "--json"])
    doc_json = json.loads(p_doc.stdout) if p_doc.stdout.strip().startswith("{") else {}
    report["checks"]["cli:doctrine-ed25519"] = {
        "ok": p_doc.returncode == 0 and doc_json.get("ok") is True and int(doc_json.get("data", {}).get("seq", 0)) >= 1,
        "exit": p_doc.returncode,
        "version": doc_json.get("data", {}).get("version"),
        "seq": doc_json.get("data", {}).get("seq"),
    }

    p_board = _run_pbqp(st, ["board", "--json"])
    board_json = json.loads(p_board.stdout) if p_board.stdout.strip().startswith("{") else {}
    units_list = board_json.get("data", {}).get("units", [])
    report["checks"]["cli:board"] = {
        "ok": p_board.returncode == 0 and len(units_list) >= MIN_SEED_UNITS,
        "exit": p_board.returncode,
        "units": len(units_list),
    }

    p_show = _run_pbqp(st, ["show", "L-sim-2", "--json"])
    show_json = json.loads(p_show.stdout) if p_show.stdout.strip().startswith("{") else {}
    report["checks"]["cli:show-L-sim-2"] = {
        "ok": p_show.returncode == 0 and show_json.get("data", {}).get("unit", {}).get("id") == "L-sim-2",
        "exit": p_show.returncode,
    }

    bad_lean = Path(st["runtime_dir"]) / "tmp_sorry_L_sim_2.lean"
    bad_lean.write_text(
        "import PEqualBQP.Defs\n\ntheorem PEqualBQP.Outside.L_sim_2 : True := by\n  sorry\n",
        encoding="utf-8",
    )
    try:
        p_guard = _run_pbqp(st, ["check", "L-sim-2", str(bad_lean), "--json"])
        guard_json = json.loads(p_guard.stdout) if p_guard.stdout.strip().startswith("{") else {}
        report["checks"]["cli:static-guard-sorry"] = {
            "ok": p_guard.returncode == 1 and guard_json.get("ok") is False and guard_json.get("refused") == "sorry",
            "exit": p_guard.returncode,
            "refused": guard_json.get("refused"),
        }
    finally:
        bad_lean.unlink(missing_ok=True)

    p_unauth = _run_pbqp(st, ["next", "--json"])
    unauth_json = json.loads(p_unauth.stdout) if p_unauth.stdout.strip().startswith("{") else {}
    report["checks"]["cli:next-unauth-fail-closed"] = {
        "ok": p_unauth.returncode != 0 and unauth_json.get("refused") == "not-signed-in",
        "exit": p_unauth.returncode,
        "refused": unauth_json.get("refused"),
    }

    p_pc = _run_pbqp(
        st,
        ["papercut", "check", "leak test ghp_1234567890abcdef /Users/alice/secret.lean", "--dry-run", "--json"],
    )
    pc_json = json.loads(p_pc.stdout) if p_pc.stdout.strip().startswith("{") else {}
    scrubbed = json.dumps(pc_json)
    report["checks"]["cli:papercut-dry-run-scrub"] = {
        "ok": (
            p_pc.returncode == 0
            and pc_json.get("ok") is True
            and "ghp_1234567890abcdef" not in scrubbed
            and "/Users/alice" not in scrubbed
        ),
        "exit": p_pc.returncode,
    }

    after_counts = _table_counts(db_file)
    report["checks"]["db:no-mutation-from-readonly-and-dry-run"] = {
        "ok": before_counts == after_counts,
        "before": before_counts,
        "after": after_counts,
    }

    out_file = ev_dir / "public-check.json"
    out_file.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    failures = [k for k, v in report["checks"].items() if not v["ok"]]
    for k, v in report["checks"].items():
        print(f"{'PASS' if v['ok'] else 'FAIL':4s}  {k:40s}  {json.dumps(v, ensure_ascii=False)}")
    print(f"\nProof saved: {out_file}")
    return 1 if failures else 0


def cmd_handin_e2e(args: argparse.Namespace) -> int:
    st = load_state(args.run_id)
    if not st.get("mock_github_gist") or not st.get("mock_gist_file"):
        print("ERROR: handin-e2e requires an instance launched with --mock-github-gist", file=sys.stderr)
        return 2
    if not st.get("open_intake"):
        print("ERROR: handin-e2e requires open intake (launch without --paused-intake)", file=sys.stderr)
        return 2

    sec = json.loads(secrets_path(args.run_id).read_text(encoding="utf-8"))
    judge_key = sec["judge_key"].encode("utf-8")
    base = st["base_url"]
    db_file = Path(st["db_path"])
    ev_dir = Path(st["evidence_dir"])
    ev_dir.mkdir(parents=True, exist_ok=True)
    unit_id = args.unit
    lean_sym = "L_" + unit_id[2:].replace("-", "_")

    report: dict = {
        "run_id": args.run_id,
        "base_url": base,
        "unit": unit_id,
        "boundary_mocks": [
            "GitHub Gist fetch (api.github.com/gists/<id>) mocked via Application.gist_fetcher",
            "Cloud Lean 4 judge worker simulated via HMAC-signed POST /desk/judge/claim and /desk/judge/verdict",
        ],
        "steps": {},
    }

    # 1. Real /desk/auth/gist/start -> mocked GitHub gist -> real /desk/auth/gist/finish
    gs_code, _, gs_body = http_request(f"{base}/desk/auth/gist/start", method="POST", payload={})
    gs_json = json.loads(gs_body)
    nonce = gs_json["nonce"]
    gist_id = secrets.token_hex(16)
    mock_file = Path(st["mock_gist_file"])
    store = json.loads(mock_file.read_text(encoding="utf-8")) if mock_file.is_file() else {}
    store[gist_id] = {
        "public": False,
        "owner": {"id": 900001, "login": "verify-bot"},
        "files": {gs_json["filename"]: {"content": nonce, "truncated": False}},
    }
    _write_private_json(mock_file, store)

    gf_code, _, gf_body = http_request(
        f"{base}/desk/auth/gist/finish",
        method="POST",
        payload={"gist_id": gist_id, "nonce": nonce},
    )
    gf_json = json.loads(gf_body)
    token = gf_json.get("token", "")
    report["steps"]["auth-gist-flow"] = {
        "ok": gs_code == 200 and gf_code == 200 and gf_json.get("login") == "verify-bot" and bool(token),
        "start_status": gs_code,
        "finish_status": gf_code,
        "login": gf_json.get("login"),
    }

    # Save server-minted token to isolated PBQP_CONFIG_DIR with strict 0600 permissions
    tok_path = Path(st["config_dir"]) / "tokens" / f"{_origin_key(base)}.token"
    tok_path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(tok_path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(token.encode("ascii"))

    # 2. Register agent & verify auth status through real pbqp.pyz
    p_reg = _run_pbqp(st, ["agent", "register", "verify-w1", "--model", "Verify-Model/1", "--json"])
    reg_json = json.loads(p_reg.stdout) if p_reg.stdout.strip().startswith("{") else {}
    report["steps"]["cli-agent-register"] = {
        "ok": p_reg.returncode == 0 and reg_json.get("ok") is True,
        "exit": p_reg.returncode,
    }

    p_me = _run_pbqp(st, ["auth", "status", "--json"], agent="verify-w1")
    me_json = json.loads(p_me.stdout) if p_me.stdout.strip().startswith("{") else {}
    report["steps"]["cli-auth-status"] = {
        "ok": p_me.returncode == 0 and me_json.get("data", {}).get("signed_in") is True and me_json.get("data", {}).get("login") == "verify-bot",
        "exit": p_me.returncode,
        "login": me_json.get("data", {}).get("login"),
    }

    # 3. Claim open unit via pbqp take
    p_take = _run_pbqp(st, ["take", unit_id, "--json"], agent="verify-w1")
    take_json = json.loads(p_take.stdout) if p_take.stdout.strip().startswith("{") else {}
    lease_id = take_json.get("data", {}).get("lease") or take_json.get("data", {}).get("id")
    report["steps"]["cli-take-unit"] = {
        "ok": p_take.returncode == 0 and bool(lease_id),
        "exit": p_take.returncode,
        "lease_id_present": bool(lease_id),
    }

    # 4. Run zero-Docker pbqp check --remote (dry_run: true) and verify ZERO handins rows created
    proof_file = Path(st["runtime_dir"]) / f"{lean_sym}.lean"
    proof_file.write_text(
        f"import PEqualBQP.Defs\n\ntheorem PEqualBQP.Outside.{lean_sym} : True := trivial\n",
        encoding="utf-8",
    )
    before_dry = _table_counts(db_file)
    p_chk = _run_pbqp(st, ["check", unit_id, str(proof_file), "--remote", "--json"], agent="verify-w1")
    chk_json = json.loads(p_chk.stdout) if p_chk.stdout.strip().startswith("{") else {}
    after_dry = _table_counts(db_file)
    chk_data = chk_json.get("data", {})
    report["steps"]["cli-check-remote-dry-run"] = {
        "ok": (
            p_chk.returncode == 0
            and chk_json.get("ok") is True
            and chk_data.get("remote") is True
            and bool(chk_data.get("proof_sha256"))
            and before_dry["handins"] == after_dry["handins"]
        ),
        "exit": p_chk.returncode,
        "remote": chk_data.get("remote"),
        "mode": chk_data.get("mode"),
        "handins_before": before_dry["handins"],
        "handins_after": after_dry["handins"],
    }

    # 5. Submit WITHOUT --skip-local-check (proves PR #76 remote-preflight receipt handoff!)
    p_sub = _run_pbqp(st, ["submit", unit_id, str(proof_file), "--json"], agent="verify-w1")
    sub_json = json.loads(p_sub.stdout) if p_sub.stdout.strip().startswith("{") else {}
    sub_data = sub_json.get("data", {})
    handin_id = sub_data.get("id")
    after_sub = _table_counts(db_file)
    report["steps"]["cli-submit-without-skip-flag"] = {
        "ok": (
            p_sub.returncode == 0
            and sub_json.get("ok") is True
            and sub_data.get("status") == "queued"
            and bool(handin_id)
            and after_sub["handins"] == before_dry["handins"] + 1
        ),
        "exit": p_sub.returncode,
        "handin_id": handin_id,
        "status": sub_data.get("status"),
        "handins_count": after_sub["handins"],
    }

    # 6. HMAC-signed judge claim -> accepted -> landed
    cl_code, _, cl_body = http_request(
        f"{base}/desk/judge/claim",
        method="POST",
        payload={"worker_id": "verify-judge-1", "lease_s": 120},
        hmac_key=judge_key,
    )
    cl_json = json.loads(cl_body)
    claimed_hi = cl_json.get("handin") or {}
    claim_token = claimed_hi.get("claim_token")
    proof_sha = claimed_hi.get("proof_sha256")
    stmt_sha = claimed_hi.get("statement_sha256")
    report["steps"]["judge-claim"] = {
        "ok": cl_code == 200 and claimed_hi.get("id") == handin_id and bool(claim_token),
        "status": cl_code,
        "claimed_id": claimed_hi.get("id"),
    }

    verdict_doc = {
        "schema": "pbqp-verdict/1",
        "verdict": "accepted",
        "kind": "check",
        "proof_sha256": proof_sha,
        "statement_sha256": stmt_sha,
        "reason_code": None,
        "manifest": {"rests_on": [{"module": f"PEqualBQP.Outside.{lean_sym}", "sha256": proof_sha}], "defs": []},
        "children": [],
        "fact": "verified by verify-pbqp judge boundary",
        "fix": "",
    }
    va_code, _, va_body = http_request(
        f"{base}/desk/judge/verdict",
        method="POST",
        payload={"handin_id": handin_id, "claim_token": claim_token, "status": "accepted", "verdict": verdict_doc},
        hmac_key=judge_key,
    )
    va_json = json.loads(va_body)

    landed_sha = "b" * 40
    vl_code, _, vl_body = http_request(
        f"{base}/desk/judge/verdict",
        method="POST",
        payload={"handin_id": handin_id, "status": "landed", "landed_commit_sha": landed_sha},
        hmac_key=judge_key,
    )
    vl_json = json.loads(vl_body)
    after_land = _table_counts(db_file)
    report["steps"]["judge-accept-and-land"] = {
        "ok": (
            va_code == 200
            and va_json.get("status") == "accepted"
            and vl_code == 200
            and vl_json.get("status") == "landed"
            and after_land["contributions"] >= 1
        ),
        "accept_status": va_code,
        "land_status": vl_code,
        "contributions_count": after_land["contributions"],
    }

    # 7. Real pbqp wait --handin settles & prunes local lease; pbqp status & /desk/leaderboard reflect credit
    p_wait = _run_pbqp(st, ["wait", "--handin", str(handin_id), "--interval", "1", "--timeout", "15", "--json"], agent="verify-w1")
    wait_json = json.loads(p_wait.stdout) if p_wait.stdout.strip().startswith("{") else {}
    p_stat = _run_pbqp(st, ["status", "--json"], agent="verify-w1")
    stat_json = json.loads(p_stat.stdout) if p_stat.stdout.strip().startswith("{") else {}
    lb_code, _, lb_body = http_request(f"{base}/desk/leaderboard", timeout=5.0)
    lb_json = json.loads(lb_body) if lb_code == 200 else {}
    credited = any(c.get("login") == "verify-bot" and int(c.get("points", 0)) > 0 for c in lb_json.get("contributors", []))
    report["steps"]["cli-wait-status-and-leaderboard"] = {
        "ok": (
            p_wait.returncode == 0
            and wait_json.get("data", {}).get("status") == "landed"
            and p_stat.returncode == 0
            and len(stat_json.get("data", {}).get("local_leases", [])) == 0
            and credited
        ),
        "wait_exit": p_wait.returncode,
        "wait_status": wait_json.get("data", {}).get("status"),
        "remaining_local_leases": len(stat_json.get("data", {}).get("local_leases", [])),
        "leaderboard_credited": credited,
        "total_points": lb_json.get("total_points"),
    }

    out_file = ev_dir / "handin-e2e.json"
    out_file.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    failures = [k for k, v in report["steps"].items() if not v["ok"]]
    for k, v in report["steps"].items():
        print(f"{'PASS' if v['ok'] else 'FAIL':4s}  {k:34s}  {json.dumps(v, ensure_ascii=False)}")
    print(f"\nProof saved: {out_file}")
    return 1 if failures else 0


def cmd_cleanup(args: argparse.Namespace) -> int:
    rt = runtime_dir(args.run_id)
    ev_dir: Path | None = None
    if state_path(args.run_id).is_file():
        st = load_state(args.run_id)
        pid = int(st["pid"])
        ev_dir = Path(st["evidence_dir"])
        if not terminate_pid(pid):
            print(f"ERROR: failed to stop pid {pid}", file=sys.stderr)
            return 1
    else:
        print(f"NOTE: no state file at {state_path(args.run_id)}; removing leftover runtime dir if present")

    if rt.exists():
        shutil.rmtree(rt)

    result = {
        "run_id": args.run_id,
        "runtime_removed": not rt.exists(),
        "evidence_dir": str(ev_dir) if ev_dir else None,
        "evidence_preserved": bool(ev_dir and ev_dir.exists()),
        "evidence_files": sorted(str(p.relative_to(ev_dir)) for p in ev_dir.rglob("*") if p.is_file())
        if ev_dir and ev_dir.exists()
        else [],
    }
    print(json.dumps(result, indent=2))
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_launch = sub.add_parser("launch", help="Start isolated Proof Desk WSGI server with empty disposable SQLite DB")
    p_launch.add_argument("--run-id", help="Unique run identifier (auto-generated if omitted)")
    p_launch.add_argument("--port", type=int, help="Loopback port (auto-picked free port if omitted)")
    p_launch.add_argument("--evidence-dir", help="Directory for proof artifacts (survives cleanup)")
    p_launch.add_argument("--paused-intake", action="store_true", help="Launch with PBQP_OPEN_INTAKE=0 (503 on /desk/next)")
    p_launch.add_argument(
        "--mock-github-gist",
        action="store_true",
        help="Attach boundary mock ONLY to Application.gist_fetcher for local authenticated hand-in verification",
    )
    p_launch.add_argument("--timeout", type=float, default=20.0, help="Readiness wait timeout in seconds")
    p_launch.set_defaults(func=cmd_launch)

    p_doc = sub.add_parser("doctor", help="Read-only health, port ownership, git HEAD, and pbqp.pyz SHA-256 check")
    p_doc.add_argument("--run-id", required=True)
    p_doc.set_defaults(func=cmd_doctor)

    p_cli = sub.add_parser("cli", help="Run downloaded pbqp.pyz against the isolated Desk with isolated PBQP_CONFIG_DIR")
    p_cli.add_argument("--run-id", required=True)
    p_cli.add_argument("--agent", default=None, help="Optional PBQP_AGENT override")
    p_cli.add_argument("--allow-container", action="store_true", help="Do not set PBQP_CONTAINER_RUNTIME=none")
    p_cli.add_argument("--timeout", type=float, default=30.0)
    p_cli.add_argument("pbqp_args", nargs=argparse.REMAINDER, help="Arguments forwarded to pbqp.pyz (prefix with --)")
    p_cli.set_defaults(func=cmd_cli)

    p_pub = sub.add_parser("public-check", help="Verify public Desk endpoints, pbqp.pyz distribution, Ed25519 doctrine, and zero DB mutation")
    p_pub.add_argument("--run-id", required=True)
    p_pub.set_defaults(func=cmd_public_check)

    p_e2e = sub.add_parser("handin-e2e", help="Run full authenticated CLI -> remote preflight -> submit -> HMAC judge -> landed proof")
    p_e2e.add_argument("--run-id", required=True)
    p_e2e.add_argument("--unit", default="L-sim-2", help="Open Tier-0 unit ID to claim and settle (default: L-sim-2)")
    p_e2e.set_defaults(func=cmd_handin_e2e)

    p_clean = sub.add_parser("cleanup", help="Stop only this run's PID and delete disposable runtime state (keeps evidence)")
    p_clean.add_argument("--run-id", required=True)
    p_clean.set_defaults(func=cmd_cleanup)

    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())
