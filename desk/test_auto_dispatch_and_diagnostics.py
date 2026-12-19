"""Tests for auto-dispatch + queue nudger, judge landing resilience, Lean diagnostics, and compose triggers."""

from __future__ import annotations

import base64
from contextlib import closing
from hashlib import sha256
import importlib.util
import io
import json
import logging
import os
from pathlib import Path
import socket
import tempfile
import threading
import time
import unittest
from unittest.mock import patch
from urllib.error import HTTPError, URLError

try:
    import yaml
except ImportError:  # pragma: no cover
    yaml = None

from desk import auth, dispatcher, handins, test_ledger
from desk.ledger import Ledger
from desk.server import Application

ROOT = Path(__file__).resolve().parents[1]
CATALOG = test_ledger.CATALOG
RECEIPT_KEY = b"r" * 32
JUDGE_KEY = b"j" * 40
START = 1_800_000_000

VALID_L_FND_1 = (
    "import PEqualBQP.Defs\n\n"
    "theorem PEqualBQP.Outside.L_fnd_1 : True := trivial\n"
)


def _load_module(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _wsgi_call(app: Application, method: str, path: str, *, token: str | None = None, body: dict | None = None, query: str = ""):
    raw = b"" if body is None else json.dumps(body).encode("utf-8")
    env = {
        "REQUEST_METHOD": method,
        "PATH_INFO": path,
        "QUERY_STRING": query,
        "CONTENT_LENGTH": str(len(raw)),
        "wsgi.input": io.BytesIO(raw),
    }
    if body is not None:
        env["CONTENT_TYPE"] = "application/json"
    if token:
        env["HTTP_AUTHORIZATION"] = f"Bearer {token}"
    captured: dict[str, object] = {}

    def start_response(status, headers):
        captured["status"] = int(status.split(" ", 1)[0])
        captured["headers"] = dict(headers)

    chunks = b"".join(app(env, start_response))
    return captured["status"], json.loads(chunks.decode("utf-8"))


class JudgeDispatcherTest(unittest.TestCase):
    def test_noop_when_unconfigured(self):
        self.assertIsNone(dispatcher.from_env("xi-zhao/pequalbqp-proofs", "main", environ={}))
        calls = []
        d_none = dispatcher.JudgeDispatcher("xi-zhao/pequalbqp-proofs", "main", None, http_post=lambda *a: calls.append(a))
        self.assertFalse(d_none.notify())
        self.assertFalse(d_none.dispatch_now())
        self.assertIsNone(d_none.start_nudger(lambda: True, poll_interval_s=0.01))
        self.assertEqual(calls, [])

        d_empty = dispatcher.JudgeDispatcher(
            "xi-zhao/pequalbqp-proofs",
            "main",
            lambda: "   ",
            http_post=lambda *a: calls.append(a),
        )
        self.assertFalse(d_empty.dispatch_now())
        self.assertEqual(calls, [])

    def test_token_file_preferred_and_fallback(self):
        with tempfile.TemporaryDirectory() as td:
            tok_file = Path(td) / "dispatch.tok"
            tok_file.write_text("  ghp_fileTokenValue1234567890  \n", encoding="utf-8")
            env = {
                "PBQP_DISPATCH_TOKEN_FILE": str(tok_file),
                "PBQP_DISPATCH_TOKEN": "ghp_envTokenValue1234567890",
            }
            self.assertEqual(dispatcher.load_env_token(env), "ghp_fileTokenValue1234567890")

            # Multiline token file is ignored and falls back cleanly to env token.
            tok_file.write_text("line1\nline2\n", encoding="utf-8")
            self.assertEqual(dispatcher.load_env_token(env), "ghp_envTokenValue1234567890")

            # Missing file falls back to env token; no env token yields None.
            missing_env = {"PBQP_DISPATCH_TOKEN_FILE": str(Path(td) / "missing.tok")}
            self.assertIsNone(dispatcher.load_env_token(missing_env))

    def test_notify_async_nonblocking_and_debounced(self):
        now = [100.0]
        started = threading.Event()
        release = threading.Event()
        finished = threading.Event()
        calls: list[tuple[str, dict, bytes]] = []

        def fake_post(url: str, headers: dict[str, str], body: bytes) -> int:
            calls.append((url, headers, body))
            started.set()
            release.wait(timeout=2.0)
            finished.set()
            return 204

        d = dispatcher.JudgeDispatcher(
            "xi-zhao/pequalbqp-proofs",
            "main",
            lambda: "github_pat_secret_token_abc",
            min_interval_s=30,
            nudge_interval_s=90,
            http_post=fake_post,
            clock=lambda: now[0],
        )
        t0 = time.perf_counter()
        self.assertTrue(d.notify())
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        self.assertLess(elapsed_ms, 50.0, "notify() must not block on HTTP POST")

        self.assertTrue(started.wait(timeout=2.0))
        # In-flight call is debounced.
        self.assertFalse(d.notify())
        release.set()
        self.assertTrue(finished.wait(timeout=2.0))
        # Wait briefly for finally block to clear _in_flight.
        deadline = time.monotonic() + 2.0
        while d._in_flight and time.monotonic() < deadline:
            time.sleep(0.005)

        # Within min_interval_s=30s -> debounced.
        now[0] = 129.0
        self.assertFalse(d.notify())
        self.assertEqual(len(calls), 1)

        # Verify request URL, headers, and JSON body.
        url, headers, body = calls[0]
        self.assertEqual(
            url,
            "https://api.github.com/repos/xi-zhao/pequalbqp-proofs/actions/workflows/judge-handin.yml/dispatches",
        )
        self.assertEqual(json.loads(body.decode("utf-8")), {"ref": "main"})
        self.assertEqual(headers["Authorization"], "Bearer github_pat_secret_token_abc")
        self.assertEqual(headers["Accept"], "application/vnd.github+json")
        self.assertEqual(headers["X-GitHub-Api-Version"], "2022-11-28")

        # After min_interval_s=30s -> dispatches again.
        now[0] = 130.5
        finished.clear()
        self.assertTrue(d.notify())
        self.assertTrue(finished.wait(timeout=2.0))
        self.assertEqual(len(calls), 2)

    def test_token_redacted_on_http_and_network_errors(self):
        secret = "ghp_SuperSecretToken9876543210"

        def fail_http(url, headers, body):
            fp = io.BytesIO(f"bad auth for Bearer {secret} ({secret})".encode("utf-8"))
            raise HTTPError(url, 401, "Unauthorized", {}, fp)

        def fail_net(url, headers, body):
            raise URLError(f"tunnel failed with {secret} and github_pat_extra99999")

        for fn in (fail_http, fail_net):
            d = dispatcher.JudgeDispatcher(
                "xi-zhao/pequalbqp-proofs",
                "main",
                lambda: secret,
                http_post=fn,
            )
            with self.assertLogs("desk.dispatcher", level=logging.WARNING) as cm:
                ok = d.dispatch_now()
            self.assertFalse(ok)
            joined = "\n".join(cm.output)
            self.assertNotIn(secret, joined)
            self.assertNotIn("github_pat_extra99999", joined)
            self.assertIn("[REDACTED]", joined)

    def test_nudger_fires_on_pending_queue_and_respects_nudge_interval(self):
        now = [500.0]
        pending_flag = [True]
        dispatched = threading.Event()
        calls = []

        def fake_post(url, headers, body):
            calls.append((url, body))
            dispatched.set()
            return 204

        d = dispatcher.JudgeDispatcher(
            "xi-zhao/pequalbqp-proofs",
            "main",
            lambda: "ghp_nudgerToken123456789",
            min_interval_s=30,
            nudge_interval_s=90,
            http_post=fake_post,
            clock=lambda: now[0],
        )
        t = d.start_nudger(lambda: pending_flag[0], poll_interval_s=0.02)
        try:
            self.assertIsNotNone(t)
            self.assertTrue(dispatched.wait(timeout=2.0))
            self.assertEqual(len(calls), 1)

            # Still <90s since last dispatch -> nudger must not fire again.
            dispatched.clear()
            now[0] = 550.0
            time.sleep(0.06)
            self.assertEqual(len(calls), 1)

            # Queue drained -> >=90s elapsed, still must not fire.
            pending_flag[0] = False
            now[0] = 600.0
            time.sleep(0.06)
            self.assertEqual(len(calls), 1)

            # Queue pending again + >=90s elapsed -> nudger fires!
            pending_flag[0] = True
            self.assertTrue(dispatched.wait(timeout=2.0))
            self.assertEqual(len(calls), 2)
        finally:
            d.stop()
            if t is not None:
                t.join(timeout=2.0)

    def test_pending_checker_and_server_handin_hook(self):
        with tempfile.TemporaryDirectory() as td:
            now = [START]
            ledger = Ledger(Path(td) / "desk.sqlite", CATALOG, "xi-zhao/pequalbqp-proofs", clock=lambda: now[0])
            notify_calls = []

            class SpyDispatcher:
                def notify(self):
                    notify_calls.append(now[0])
                    return True

            app = Application(
                ledger,
                "client-id",
                RECEIPT_KEY,
                clock=lambda: now[0],
                judge_key=JUDGE_KEY,
                dispatcher=SpyDispatcher(),
            )
            with ledger.tx() as c:
                token = auth.mint(c, {"id": 42, "login": "alice"}, now[0])

            st, nxt = _wsgi_call(app, "GET", "/desk/next", token=token, query="unit=L-fnd-1&model=test")
            self.assertEqual(st, 200)
            lid = nxt["lease"]["id"]

            checker = dispatcher.make_pending_checker(ledger, clock=lambda: now[0])
            self.assertFalse(checker())

            # dry_run does NOT notify dispatcher.
            st, res = _wsgi_call(
                app,
                "POST",
                "/desk/handin",
                token=token,
                body={"lease": lid, "unit": "L-fnd-1", "kind": "check", "content": VALID_L_FND_1, "dry_run": True},
            )
            self.assertEqual(st, 200)
            self.assertEqual(notify_calls, [])
            self.assertFalse(checker())

            # Real hand-in (created=True -> 201) notifies dispatcher once.
            st, res = _wsgi_call(
                app,
                "POST",
                "/desk/handin",
                token=token,
                body={"lease": lid, "unit": "L-fnd-1", "kind": "check", "content": VALID_L_FND_1},
            )
            self.assertEqual(st, 201)
            self.assertEqual(len(notify_calls), 1)
            self.assertTrue(checker())
            hid = res["id"]

            # Idempotent resubmit (created=False -> 200) does NOT notify again.
            st, _ = _wsgi_call(
                app,
                "POST",
                "/desk/handin",
                token=token,
                body={"lease": lid, "unit": "L-fnd-1", "kind": "check", "content": VALID_L_FND_1},
            )
            self.assertEqual(st, 200)
            self.assertEqual(len(notify_calls), 1)

            # Move hand-in to fresh accepted -> not pending until past ACCEPTED_LAND_TIMEOUT_S.
            with ledger.tx() as c:
                c.execute(
                    "UPDATE handins SET status='accepted', judged_at=?, landed_commit_sha=NULL WHERE id=?",
                    (now[0], hid),
                )
            self.assertFalse(checker())

            now[0] += handins.ACCEPTED_LAND_TIMEOUT_S + 5
            self.assertTrue(checker())


class JudgeWorkerResilienceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.worker = _load_module("pbqp_judge_worker_resilience", ROOT / ".github" / "scripts" / "judge_worker.py")

    def test_patch_timeout_reconciles_to_idempotent_existing(self):
        w = self.worker
        proof_bytes = VALID_L_FND_1.encode("utf-8")
        proof_sha = sha256(proof_bytes).hexdigest()
        actual_sha = "a" * 40
        parent_sha = "1" * 40
        tree_sha = "2" * 40
        blob_sha = "3" * 40
        new_tree_sha = "4" * 40
        created_commit_sha = "5" * 40

        seen_calls = []

        def fake_gh(token, path, *, method="GET", body=None):
            seen_calls.append((method, path))
            if method == "GET" and path.startswith("repos/o/r/git/ref/heads/main"):
                return 200, {"object": {"sha": parent_sha}}
            if method == "GET" and path == f"repos/o/r/git/commits/{parent_sha}":
                return 200, {"tree": {"sha": tree_sha}}
            if method == "POST" and path == "repos/o/r/git/blobs":
                return 201, {"sha": blob_sha}
            if method == "POST" and path == "repos/o/r/git/trees":
                return 201, {"sha": new_tree_sha}
            if method == "POST" and path == "repos/o/r/git/commits":
                return 201, {"sha": created_commit_sha}
            if method == "POST" and path == f"repos/o/r/statuses/{created_commit_sha}":
                return 201, {"state": "success"}
            if method == "PATCH" and path == "repos/o/r/git/refs/heads/main":
                raise w.WorkerError("GitHub API PATCH repos/o/r/git/refs/heads/main failed: timed out")
            if method == "GET" and path.startswith("repos/o/r/contents/lean/PEqualBQP/Outside/L_fnd_1.lean?ref=main"):
                return 200, {"content": base64.b64encode(proof_bytes).decode("ascii")}
            if method == "GET" and path.startswith("repos/o/r/commits?path="):
                return 200, [{"sha": actual_sha}]
            raise AssertionError(f"unexpected call: {method} {path}")

        with patch.object(w, "_github_api_call", side_effect=fake_gh):
            sha, mode = w._land_via_attested_ff(
                token="ghs_token1234567890",
                attest_token="ghs_attest1234567890",
                repo="o/r",
                branch="main",
                path="lean/PEqualBQP/Outside/L_fnd_1.lean",
                proof_bytes=proof_bytes,
                message="Land verified proof",
                hid="hi_0123456789ab",
                unit_id="L-fnd-1",
            )
        self.assertEqual(mode, "idempotent_existing")
        self.assertEqual(sha, actual_sha)
        self.assertIn(("PATCH", "repos/o/r/git/refs/heads/main"), seen_calls)
        self.assertTrue(any(m == "GET" and "contents/" in p for m, p in seen_calls))

    def test_patch_502_not_landed_retries_and_succeeds(self):
        w = self.worker
        proof_bytes = VALID_L_FND_1.encode("utf-8")
        parent_sha = "1" * 40
        tree_sha = "2" * 40
        blob_sha = "3" * 40
        new_tree_sha = "4" * 40
        created_commit_sha = "5" * 40
        patch_attempts = [0]

        def fake_gh(token, path, *, method="GET", body=None):
            if method == "GET" and path.startswith("repos/o/r/contents/"):
                return 404, {"message": "Not Found"}
            if method == "GET" and path.startswith("repos/o/r/git/ref/heads/main"):
                return 200, {"object": {"sha": parent_sha}}
            if method == "GET" and path == f"repos/o/r/git/commits/{parent_sha}":
                return 200, {"tree": {"sha": tree_sha}}
            if method == "POST" and path == "repos/o/r/git/blobs":
                return 201, {"sha": blob_sha}
            if method == "POST" and path == "repos/o/r/git/trees":
                return 201, {"sha": new_tree_sha}
            if method == "POST" and path == "repos/o/r/git/commits":
                return 201, {"sha": created_commit_sha}
            if method == "POST" and path == f"repos/o/r/statuses/{created_commit_sha}":
                return 201, {"state": "success"}
            if method == "PATCH" and path == "repos/o/r/git/refs/heads/main":
                patch_attempts[0] += 1
                if patch_attempts[0] == 1:
                    return 502, {"message": "Bad Gateway"}
                return 200, {"object": {"sha": created_commit_sha}}
            raise AssertionError(f"unexpected call: {method} {path}")

        with patch.object(w, "_github_api_call", side_effect=fake_gh), patch.object(w.time, "sleep"):
            sha, mode = w._land_via_attested_ff(
                token="ghs_token1234567890",
                attest_token="ghs_attest1234567890",
                repo="o/r",
                branch="main",
                path="lean/PEqualBQP/Outside/L_fnd_1.lean",
                proof_bytes=proof_bytes,
                message="Land verified proof",
                hid="hi_0123456789ab",
                unit_id="L-fnd-1",
            )
        self.assertEqual(patch_attempts[0], 2)
        self.assertEqual(mode, "attested_ff")
        self.assertEqual(sha, created_commit_sha)

    def test_cmd_land_callback_uses_six_retries_with_capped_exponential_backoff(self):
        w = self.worker
        attempts = [0]
        sleeps: list[float] = []

        class FakeResp:
            def __enter__(self):
                return self

            def __exit__(self, *a):
                return False

            def read(self, n=-1):
                return json.dumps({"status": "landed", "points": 45}).encode("utf-8")

        class FakeOpener:
            def open(self, req, timeout=None):
                attempts[0] += 1
                if attempts[0] < 6:
                    if attempts[0] % 2 == 1:
                        raise HTTPError(req.full_url, 503, "Service Unavailable", {}, io.BytesIO(b"busy"))
                    raise socket.timeout("timed out")
                return FakeResp()

        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            proof_bytes = VALID_L_FND_1.encode("utf-8")
            proof_sha = sha256(proof_bytes).hexdigest()
            stmt_sha = sha256(b"True").hexdigest()
            proof_file = td_path / "proof.lean"
            handin_file = td_path / "handin.json"
            verdict_file = td_path / "verdict.json"
            proof_file.write_bytes(proof_bytes)
            handin_file.write_text(
                json.dumps(
                    {
                        "id": "hi_0123456789abcdef",
                        "unit_id": "L-fnd-1",
                        "kind": "check",
                        "path": "lean/PEqualBQP/Outside/L_fnd_1.lean",
                        "proof_sha256": proof_sha,
                        "statement_sha256": stmt_sha,
                        "claim_token": "tok123",
                    }
                ),
                encoding="utf-8",
            )
            verdict_file.write_text(
                json.dumps(
                    {
                        "schema": "pbqp-verdict/1",
                        "verdict": "accepted",
                        "kind": "check",
                        "proof_sha256": proof_sha,
                        "statement_sha256": stmt_sha,
                    }
                ),
                encoding="utf-8",
            )
            args = w.build_parser().parse_args(
                [
                    "land",
                    "--handin-json",
                    str(handin_file),
                    "--proof-file",
                    str(proof_file),
                    "--verdict-file",
                    str(verdict_file),
                    "--dry-run-land",
                    "--desk-url",
                    "https://desk.example.test",
                ]
            )
            with (
                patch.dict(os.environ, {"PBQP_JUDGE_KEY": "k" * 40}, clear=False),
                patch.object(w, "_build_desk_opener", return_value=FakeOpener()),
                patch.object(w.time, "sleep", side_effect=lambda s: sleeps.append(s)),
            ):
                rc = w.cmd_land(args)
        self.assertEqual(rc, 0)
        self.assertEqual(attempts[0], 6)
        self.assertEqual(sleeps, [1.0, 2.0, 4.0, 8.0, 12.0])
        self.assertLessEqual(sum(sleeps), 30.0)


class CheckerDiagnosticsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.entry = _load_module("pbqp_checker_entry_diag", ROOT / "tools" / "checker_entry.py")

    def test_strips_lake_trailer_and_keeps_real_lean_errors_with_context(self):
        stdout = "\n".join(
            [
                "info: [1/2] Built PEqualBQP.Defs",
                "warning: PEqualBQP/Outside/L_fnd_1.lean:4:0: unused variable `x`",
                "error: PEqualBQP/Outside/L_fnd_1.lean:12:4: type mismatch",
                "  rfl",
                "has type",
                "  1 = 1 : Prop",
                "but is expected to have type",
                "  1 = 2 : Prop",
                "error: PEqualBQP/Outside/L_fnd_1.lean:18:2: unknown identifier 'missing_lemma'",
                "error: Lean exited with code 1",
                "Some required targets logged failures:",
                "- PEqualBQP.Outside.L_fnd_1",
                "error: build failed",
                "REJECTED (does-not-compile): PEqualBQP.Outside.L_fnd_1 does not build in the pinned environment",
            ]
        )
        verdict, reason_code, manifest, children, fact, _fix = self.entry._parse_check_lean_output(
            "check", 1, stdout, ""
        )
        self.assertEqual(verdict, "rejected")
        self.assertEqual(reason_code, "kernel")
        self.assertIsNone(manifest)
        self.assertEqual(children, [])
        self.assertIn("PEqualBQP/Outside/L_fnd_1.lean:12:4: type mismatch", fact)
        self.assertIn("but is expected to have type", fact)
        self.assertIn("1 = 2 : Prop", fact)
        self.assertIn("PEqualBQP/Outside/L_fnd_1.lean:18:2: unknown identifier 'missing_lemma'", fact)
        self.assertNotIn("Some required targets logged failures", fact)
        self.assertNotIn("- PEqualBQP.Outside.L_fnd_1", fact)
        self.assertNotIn("error: build failed", fact)
        self.assertNotIn("unused variable", fact)

    def test_supports_file_line_col_error_format_and_800_char_budget(self):
        long_detail = "expected " + ("Nat -> " * 120) + "Bool"
        stdout = "\n".join(
            [
                f"PEqualBQP/Outside/L_fnd_2.lean:9:14: error: {long_detail}",
                "Some required targets logged failures:",
                "- PEqualBQP.Outside.L_fnd_2",
                "error: build failed",
                "REJECTED (does-not-compile): PEqualBQP.Outside.L_fnd_2 does not build in the pinned environment",
            ]
        )
        verdict, reason_code, _, _, fact, _ = self.entry._parse_check_lean_output("check", 1, stdout, "")
        self.assertEqual(verdict, "rejected")
        self.assertEqual(reason_code, "kernel")
        self.assertIn("PEqualBQP/Outside/L_fnd_2.lean:9:14: error:", fact)
        # Diagnostic payload exceeds the old 400-char cap and is capped at 800 chars.
        inner = fact.split("(", 1)[1].rsplit(")", 1)[0]
        self.assertGreater(len(inner), 600)
        self.assertLessEqual(len(inner), 800)
        self.assertTrue(inner.endswith("..."))


class ComposeWorkflowTriggerTest(unittest.TestCase):
    def test_compose_triggers_after_judge_direct_handins(self):
        compose_path = ROOT / ".github" / "workflows" / "compose.yml"
        judge_path = ROOT / ".github" / "workflows" / "judge-handin.yml"
        compose_text = compose_path.read_text(encoding="utf-8")
        judge_text = judge_path.read_text(encoding="utf-8")

        self.assertIn("name: Judge direct hand-ins", judge_text)
        self.assertIn("'Proof verification'", compose_text)
        self.assertIn("'Judge direct hand-ins'", compose_text)

        if yaml is not None:
            compose_wf = yaml.safe_load(compose_text)
            judge_wf = yaml.safe_load(judge_text)
            on_block = compose_wf.get("on", compose_wf.get(True))
            workflows = on_block["workflow_run"]["workflows"]
            self.assertIn("Proof verification", workflows)
            self.assertIn(judge_wf["name"], workflows)
            self.assertIn("Judge direct hand-ins", workflows)


if __name__ == "__main__":
    unittest.main()
