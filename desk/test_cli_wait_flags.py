"""Regression tests for pbqp wait modes, non-JSON HTTP error mapping, and catalog/CI flags."""

from __future__ import annotations

from contextlib import redirect_stderr, redirect_stdout
from hashlib import sha256
from http.server import BaseHTTPRequestHandler, HTTPServer
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import threading
import time
import unittest
from unittest.mock import patch
from wsgiref.simple_server import WSGIRequestHandler, make_server

ROOT = Path(__file__).resolve().parents[1]
CLI_ROOT = ROOT / "cli"
for p in (str(ROOT), str(CLI_ROOT)):
    if p not in sys.path:
        sys.path.insert(0, p)

from desk import auth, handins, test_ledger  # noqa: E402
from desk.ledger import Ledger  # noqa: E402
from desk.server import Application  # noqa: E402
from pbqp import __main__ as pbqp_main  # noqa: E402
from pbqp.core import DeskClient, Refusal, save_token  # noqa: E402


class _MutableClock:
    def __init__(self, initial: int) -> None:
        self.now = int(initial)

    def __call__(self) -> int:
        return self.now


class _QuietWSGIHandler(WSGIRequestHandler):
    def log_message(self, format, *args):
        pass


def _start_wsgi(app):
    srv = make_server("127.0.0.1", 0, app, handler_class=_QuietWSGIHandler)
    t = threading.Thread(target=srv.serve_forever, daemon=True)
    t.start()
    return srv, f"http://127.0.0.1:{srv.server_address[1]}"


class CliWaitAndErrorTests(unittest.TestCase):
    def setUp(self):
        self.tmp_obj = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp_obj.cleanup)
        self.tmp = Path(self.tmp_obj.name)
        self.config_dir = self.tmp / "config"
        self.clock = _MutableClock(test_ledger.START + 10_000)
        self.db = self.tmp / "desk.sqlite"
        self.ledger = Ledger(
            self.db,
            test_ledger.CATALOG,
            test_ledger.REPO,
            clock=lambda: test_ledger.START,
            fairness_policy=True,
        )
        self.app = Application(
            self.ledger,
            "test-client-id",
            b"r" * 32,
            self.clock,
            judge_key=b"j" * 40,
        )
        self.srv, self.origin = _start_wsgi(self.app)
        self.addCleanup(self.srv.shutdown)
        self.addCleanup(self.srv.server_close)

        env_patch = patch.dict(
            os.environ,
            {
                "PBQP_CONFIG_DIR": str(self.config_dir),
                "PBQP_DESK_URL": self.origin,
                "PBQP_CONTAINER_RUNTIME": "none",
            },
        )
        env_patch.start()
        self.addCleanup(env_patch.stop)

    def _run_cli(self, *argv: str, origin: str | None = None) -> tuple[int, str, str]:
        out = io.StringIO()
        err = io.StringIO()
        env_extra = {"PBQP_DESK_URL": origin} if origin else {}
        with patch.dict(os.environ, env_extra), redirect_stdout(out), redirect_stderr(err):
            rc = pbqp_main.main(list(argv))
        return rc, out.getvalue(), err.getvalue()

    def _run_json(self, *argv: str, expect_ok: bool = True, origin: str | None = None) -> tuple[int, dict]:
        rc, stdout, stderr = self._run_cli(*argv, "--json", origin=origin)
        payload = json.loads(stdout)
        if expect_ok:
            self.assertEqual(rc, 0, (argv, payload, stderr))
            self.assertTrue(payload.get("ok"), payload)
        else:
            self.assertNotEqual(rc, 0, (argv, payload, stderr))
            self.assertFalse(payload.get("ok"), payload)
        return rc, payload

    def _mint_for(self, actor: dict, origin: str | None = None) -> str:
        with self.ledger.tx() as c:
            tok = auth.mint(c, actor, self.clock())
        save_token(origin or self.origin, tok)
        return tok

    def _submit_fixture_handin(self, actor: dict, unit_id: str) -> str:
        self._mint_for(actor)
        _, next_res = self._run_json("next", "--unit", unit_id)
        stmt = next_res["data"]["gap"]["statement"]
        mod = unit_id.replace("-", "_")
        proof_file = self.tmp / f"{mod}.lean"
        proof_file.write_text(
            f"import PEqualBQP.Defs\n\ntheorem PEqualBQP.Outside.{mod} : ({stmt}) := by\n  trivial\n",
            encoding="utf-8",
        )
        _, sub_res = self._run_json("submit", unit_id, str(proof_file), "--skip-local-check")
        return sub_res["data"]["id"]

    def _settle_next_handin(self, status_val: str = "accepted", *, land: bool = False) -> None:
        with self.ledger.tx() as c:
            claimed = handins.claim(c, self.ledger, {"worker_id": "test-judge"}, self.clock() + 1)
            hi = claimed["handin"]
            v = {
                "schema": "pbqp-verdict/1",
                "verdict": status_val,
                "kind": hi["kind"],
                "proof_sha256": hi["proof_sha256"],
                "statement_sha256": hi["statement_sha256"],
                "reason_code": "kernel" if status_val == "rejected" else None,
                "children": [],
                "fact": "bad proof" if status_val == "rejected" else "ok",
                "fix": "fix proof" if status_val == "rejected" else "",
            }
            handins.verdict(
                c,
                self.ledger,
                {"handin_id": hi["id"], "claim_token": hi["claim_token"], "status": status_val, "verdict": v},
                self.clock() + 2,
            )
            if land and status_val == "accepted":
                commit_sha = sha256(hi["id"].encode("utf-8")).hexdigest()[:40]
                handins.verdict(
                    c,
                    self.ledger,
                    {"handin_id": hi["id"], "status": "landed", "landed_commit_sha": commit_sha},
                    self.clock() + 3,
                )

    def test_bare_wait_without_saved_handin_refuses_without_polling_units(self):
        units_hits = []

        class SpyHandler(BaseHTTPRequestHandler):
            def do_GET(self):
                if self.path.startswith("/desk/units"):
                    units_hits.append(self.path)
                    body = json.dumps({"units": [{"id": "L-fnd-4", "status": "open", "level": "warmup"}]}).encode()
                    self.send_response(200)
                else:
                    body = b"{}"
                    self.send_response(404)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            def log_message(self, format, *args):
                pass

        spy = HTTPServer(("127.0.0.1", 0), SpyHandler)
        threading.Thread(target=spy.serve_forever, daemon=True).start()
        self.addCleanup(spy.shutdown)
        self.addCleanup(spy.server_close)
        spy_origin = f"http://127.0.0.1:{spy.server_address[1]}"

        rc, payload = self._run_json("wait", expect_ok=False, origin=spy_origin)
        self.assertEqual(rc, 2)
        self.assertEqual(payload["refused"], "bad-request")
        self.assertIn("--handin", payload["fix"])
        self.assertIn("--work", payload["fix"])
        self.assertEqual(units_hits, [])

    def test_bare_wait_polls_saved_handin_and_refuses_after_terminal(self):
        hid = self._submit_fixture_handin(test_ledger.ALICE, "L-fnd-4")

        def settle_soon():
            time.sleep(0.08)
            self._settle_next_handin("accepted", land=True)

        threading.Thread(target=settle_soon, daemon=True).start()
        _, wait_res = self._run_json("wait", "--interval", "0.02", "--max-interval", "0.04", "--timeout", "2")
        self.assertEqual(wait_res["data"]["mode"], "handin")
        self.assertEqual(wait_res["data"]["handin_id"], hid)
        self.assertEqual(wait_res["data"]["status"], "landed")

        rc2, err2 = self._run_json("wait", expect_ok=False)
        self.assertEqual(rc2, 2)
        self.assertEqual(err2["refused"], "bad-request")
        self.assertIn("--handin", err2["fix"])
        self.assertIn("--work", err2["fix"])

    def test_wait_work_respects_join_open_flag(self):
        self.app.open_intake = False
        rc, err = self._run_json(
            "wait", "--work", "--interval", "0.02", "--max-interval", "0.04", "--timeout", "0.10", expect_ok=False
        )
        self.assertEqual(rc, 2)
        self.assertEqual(err["refused"], "timeout")

        def reopen_soon():
            time.sleep(0.08)
            self.app.open_intake = True

        threading.Thread(target=reopen_soon, daemon=True).start()
        _, ok_res = self._run_json("wait", "--work", "--interval", "0.02", "--max-interval", "0.04", "--timeout", "2")
        self.assertEqual(ok_res["data"]["mode"], "work")
        self.assertGreater(ok_res["data"]["open_count"], 0)

    def test_wait_work_filters_by_account_tier_allowed_levels(self):
        with self.ledger.tx() as c:
            idx = 0
            for u in test_ledger.CATALOG:
                if u["level"] in ("warmup", "solid"):
                    idx += 1
                    holder = {"id": 1000 + idx, "login": f"holder-{idx}"}
                    self.ledger.next(c, holder, self.clock(), unit=u["id"])

        self._mint_for(test_ledger.ALICE)
        rc0, err0 = self._run_json(
            "wait", "--work", "--interval", "0.02", "--max-interval", "0.04", "--timeout", "0.10", expect_ok=False
        )
        self.assertEqual(rc0, 2)
        self.assertEqual(err0["refused"], "timeout")

        def release_solid_soon():
            time.sleep(0.08)
            with self.ledger.tx() as c:
                row = c.execute("SELECT id, actor_id, login FROM leases WHERE unit_id='L-fnd-1' AND ended IS NULL").fetchone()
                self.ledger.update(c, {"id": row["actor_id"], "login": row["login"]}, self.clock() + 1, row["id"], "no-time")

        threading.Thread(target=release_solid_soon, daemon=True).start()
        _, alice_wait = self._run_json("wait", "--work", "--interval", "0.02", "--max-interval", "0.04", "--timeout", "2")
        self.assertEqual(alice_wait["data"]["mode"], "work")
        self.assertEqual([u["id"] for u in alice_wait["data"]["units"]], ["L-fnd-1"])

        bob_actor = {"id": 888, "login": "tier1-bob"}
        self._submit_fixture_handin(bob_actor, "L-fnd-1")
        self._settle_next_handin("accepted", land=True)
        _, bob_wait = self._run_json("wait", "--work", "--interval", "0.02", "--max-interval", "0.04", "--timeout", "1")
        self.assertEqual(bob_wait["data"]["mode"], "work")
        levels = {u["level"] for u in bob_wait["data"]["units"]}
        self.assertTrue(levels <= {"warmup", "solid", "hard"}, levels)
        self.assertIn("hard", levels)

    def test_wait_work_blocks_while_account_cooldown_active(self):
        for idx, uid in enumerate(("L-fnd-4", "L-fnd-5")):
            self._submit_fixture_handin(test_ledger.ALICE, uid)
            self._settle_next_handin("rejected")
            with self.ledger.tx() as c:
                row = c.execute(
                    "SELECT id FROM leases WHERE actor_id=? AND unit_id=? AND ended IS NULL",
                    (test_ledger.ALICE["id"], uid),
                ).fetchone()
                if row:
                    self.ledger.update(c, test_ledger.ALICE, self.clock() + idx + 1, row["id"], "no-time")

        rc_cd, err_cd = self._run_json(
            "wait", "--work", "--interval", "0.02", "--max-interval", "0.04", "--timeout", "0.10", expect_ok=False
        )
        self.assertEqual(rc_cd, 2)
        self.assertEqual(err_cd["refused"], "timeout")

        def expire_cooldown():
            time.sleep(0.08)
            self.clock.now += 400

        threading.Thread(target=expire_cooldown, daemon=True).start()
        _, ok_after = self._run_json("wait", "--work", "--interval", "0.02", "--max-interval", "0.04", "--timeout", "2")
        self.assertEqual(ok_after["data"]["mode"], "work")
        self.assertGreater(ok_after["data"]["open_count"], 0)

    def test_desk_client_maps_non_json_and_json_http_errors(self):
        cases: list[tuple[int, bytes, str, int]] = [
            (503, b"", "paused", 2),
            (503, b"<html>503 Service Temporarily Unavailable</html>", "paused", 2),
            (503, b'{"error":"assignments are paused"}', "paused", 2),
            (413, b"", "too-long", 2),
            (413, b"Payload Too Large", "too-long", 2),
            (413, b'{"error":"body too large"}', "too-long", 2),
            (429, b"", "rate", 2),
            (429, b"Too Many Requests", "rate", 2),
            (429, b'{"error":"rate limit exceeded"}', "rate", 2),
            (502, b"Bad Gateway", "internal", 3),
            (200, b"not json", "network-error", 2),
        ]
        queue = list(cases)

        class ErrorHandler(BaseHTTPRequestHandler):
            def do_GET(self):
                status, body, _, _ = queue.pop(0)
                self.send_response(status)
                self.send_header("Content-Type", "text/plain")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            def log_message(self, format, *args):
                pass

        err_srv = HTTPServer(("127.0.0.1", 0), ErrorHandler)
        threading.Thread(target=err_srv.serve_forever, daemon=True).start()
        self.addCleanup(err_srv.shutdown)
        self.addCleanup(err_srv.server_close)

        client = DeskClient(f"http://127.0.0.1:{err_srv.server_address[1]}")
        for status, _, expected_code, expected_exit in list(cases):
            with self.subTest(status=status, expected_code=expected_code):
                with self.assertRaises(Refusal) as ctx:
                    client.request_json("/desk/head", auth=False)
                self.assertEqual(ctx.exception.code, expected_code)
                self.assertEqual(ctx.exception.exit_code, expected_exit)
                if status != 200:
                    self.assertNotIn("Invalid JSON", ctx.exception.fact)

    def test_season1_endgame_and_authoritative_workflow_flags(self):
        catalog_text = (ROOT / "units" / "season-1.json").read_text(encoding="utf-8")
        self.assertNotIn("--kind cut", catalog_text)
        units = {u["id"]: u for u in json.loads(catalog_text)["units"]}
        for uid in ("L-end-1", "L-end-2", "L-end-3", "L-end-7", "L-end-8"):
            combined = f"{units[uid].get('context', '')}\n{units[uid].get('sketch', '')}"
            self.assertIn("--reduce", combined, uid)

        wf_text = (ROOT / ".github" / "workflows" / "authoritative.yml").read_text(encoding="utf-8")
        self.assertNotIn("pbqp submit <UNIT> --send", wf_text)
        self.assertIn("pbqp submit <UNIT> <file.lean>", wf_text)


if __name__ == "__main__":
    unittest.main()
