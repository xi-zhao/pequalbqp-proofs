"""Regression tests for P0/P1/P2 CLI & Desk multi-agent swarm fixes."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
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
from urllib.parse import parse_qs, urlsplit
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
from pbqp.core import (  # noqa: E402
    DeskClient,
    active_model_name,
    file_lock,
    lease_path,
    load_doctrine_cache,
    load_lease,
    load_origin_state,
    origin_state_path,
    save_origin_state,
    save_token,
)
from pbqp.verbs import work as pbqp_work  # noqa: E402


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


class CliSwarmFixesTests(unittest.TestCase):
    def setUp(self):
        self.tmp_obj = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp_obj.cleanup)
        self.tmp = Path(self.tmp_obj.name)
        self.config_dir = self.tmp / "config"
        self.clock = _MutableClock(test_ledger.START + 20_000)
        self.db = self.tmp / "desk.sqlite"
        self.ledger = Ledger(
            self.db,
            test_ledger.CATALOG,
            test_ledger.REPO,
            clock=lambda: test_ledger.START,
            fairness_policy=False,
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

    def _run_cli(self, *argv: str, origin: str | None = None, env_extra: dict | None = None) -> tuple[int, str, str]:
        out = io.StringIO()
        err = io.StringIO()
        extra = dict(env_extra or {})
        if origin:
            extra["PBQP_DESK_URL"] = origin
        with patch.dict(os.environ, extra), redirect_stdout(out), redirect_stderr(err):
            rc = pbqp_main.main(list(argv))
        return rc, out.getvalue(), err.getvalue()

    def _run_json(self, *argv: str, expect_ok: bool = True, origin: str | None = None, env_extra: dict | None = None) -> tuple[int, dict]:
        rc, stdout, stderr = self._run_cli(*argv, "--json", origin=origin, env_extra=env_extra)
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

    def _write_proof(self, unit_id: str, statement: str, suffix: str = "") -> Path:
        mod = unit_id.replace("-", "_")
        p = self.tmp / f"{mod}{suffix}.lean"
        p.write_text(
            f"import PEqualBQP.Defs\n\ntheorem PEqualBQP.Outside.{mod} : ({statement}) := by\n  trivial\n",
            encoding="utf-8",
        )
        return p

    def _judge_accept_and_optionally_land(self, *, land: bool = False, commit_char: str = "a") -> dict:
        with self.ledger.tx() as c:
            claimed = handins.claim(c, self.ledger, {"worker_id": "swarm-judge"}, self.clock() + 1)
            hi = claimed["handin"]
            v = {
                "schema": "pbqp-verdict/1",
                "verdict": "accepted",
                "kind": hi["kind"],
                "proof_sha256": hi["proof_sha256"],
                "statement_sha256": hi["statement_sha256"],
                "children": [],
                "fact": "ok",
                "fix": "",
            }
            handins.verdict(
                c,
                self.ledger,
                {"handin_id": hi["id"], "claim_token": hi["claim_token"], "status": "accepted", "verdict": v},
                self.clock() + 2,
            )
            if land:
                handins.verdict(
                    c,
                    self.ledger,
                    {"handin_id": hi["id"], "status": "landed", "landed_commit_sha": commit_char * 40},
                    self.clock() + 3,
                )
        return hi

    def test_01_multi_agent_model_attribution_client_and_server_fallback(self):
        self._mint_for(test_ledger.ALICE)

        # Register sonnet-1 then opus-1: opus-1 must NOT clobber sonnet-1's default or stored model.
        self._run_json("agent", "register", "sonnet-1", "--model", "claude-sonnet-5-5-high")
        self._run_json("agent", "register", "opus-1", "--model", "claude-opus-5-5-high")

        st = load_origin_state(self.origin)
        self.assertEqual(st["agent_name"], "sonnet-1")
        self.assertEqual(st["model"], "claude-sonnet-5-5-high")
        self.assertEqual(st["agent_models"]["sonnet-1"], "claude-sonnet-5-5-high")
        self.assertEqual(st["agent_models"]["opus-1"], "claude-opus-5-5-high")

        # Client-side resolution per agent
        self.assertEqual(active_model_name(self.origin, None, agent_name="sonnet-1"), "claude-sonnet-5-5-high")
        self.assertEqual(active_model_name(self.origin, None, agent_name="opus-1"), "claude-opus-5-5-high")
        self.assertEqual(active_model_name(self.origin, "explicit-m", agent_name="sonnet-1"), "explicit-m")

        # Updating opus-1 model must not clobber default sonnet-1
        self._run_json("agent", "model", "opus-1", "claude-opus-5-6")
        st2 = load_origin_state(self.origin)
        self.assertEqual(st2["agent_name"], "sonnet-1")
        self.assertEqual(st2["model"], "claude-sonnet-5-5-high")
        self.assertEqual(st2["agent_models"]["opus-1"], "claude-opus-5-6")

        # pbqp --agent sonnet-1 take resolves claude-sonnet-5-5-high both client-side and on server
        _, take_s = self._run_json("--agent", "sonnet-1", "take", "L-fnd-1")
        self.assertEqual(take_s["data"]["lease"]["model"], "claude-sonnet-5-5-high")

        # pbqp --agent opus-1 take resolves claude-opus-5-6
        _, take_o = self._run_json("--agent", "opus-1", "take", "L-fnd-2", "--another")
        self.assertEqual(take_o["data"]["lease"]["model"], "claude-opus-5-6")
        self._run_json("--agent", "sonnet-1", "drop", "L-fnd-1", "--why", "no-time")
        self._run_json("--agent", "opus-1", "drop", "L-fnd-2", "--why", "no-time")

        # Server-side fallback when ?model is omitted OR ?model=unknown
        raw_client = DeskClient(self.origin, agent_name="sonnet-1")
        res_omitted = raw_client.request_json("/desk/next", query={"unit": "L-fnd-4", "another": "1"}, auth=True)
        self.assertEqual(res_omitted["lease"]["model"], "claude-sonnet-5-5-high")

        res_unknown = raw_client.request_json(
            "/desk/next", query={"unit": "L-fnd-5", "another": "1", "model": "unknown"}, auth=True
        )
        self.assertEqual(res_unknown["lease"]["model"], "claude-sonnet-5-5-high")
        raw_client.request_json("/desk/release", body={"lease": res_omitted["lease"]["id"], "reason": "no-time"}, auth=True)
        raw_client.request_json("/desk/release", body={"lease": res_unknown["lease"]["id"], "reason": "no-time"}, auth=True)

        # Agent registered ONLY on server (absent from local agent_models) must NOT inherit sibling sonnet-1 model;
        # client omits ?model and server resolves from agents table.
        with self.ledger.tx() as c:
            auth.register_agent(c, test_ledger.ALICE, "remote-only", model="gemini-4-pro", has_model=True, now=self.clock())
        self.assertIsNone(active_model_name(self.origin, None, agent_name="remote-only"))
        _, take_r = self._run_json("--agent", "remote-only", "take", "L-fnd-6", "--another")
        self.assertEqual(take_r["data"]["lease"]["model"], "gemini-4-pro")

        # Legacy single-model state.json (no agent_name / no agent_models) remains backward compatible.
        save_origin_state(self.origin, {"model": "legacy-model-1"})
        self.assertEqual(active_model_name(self.origin, None), "legacy-model-1")
        self.assertEqual(active_model_name(self.origin, None, agent_name="any-worker"), "legacy-model-1")

    def test_02_wait_continues_past_accepted_and_id_lookup_past_200_rows_with_privacy(self):
        self._mint_for(test_ledger.ALICE)
        self._run_json("agent", "register", "waiter-1", "--model", "claude-sonnet-5-5-high")
        _, next_res = self._run_json("--agent", "waiter-1", "take", "L-fnd-4")
        stmt = next_res["data"]["gap"]["statement"]
        proof = self._write_proof("L-fnd-4", stmt)
        _, sub_res = self._run_json("--agent", "waiter-1", "submit", "L-fnd-4", str(proof), "--skip-local-check")
        hid = sub_res["data"]["id"]

        # Transition to accepted FIRST, wait a moment, THEN land -> pbqp wait MUST stay waiting through accepted!
        saw_accepted_stage = threading.Event()

        def staged_settle():
            time.sleep(0.05)
            hi = self._judge_accept_and_optionally_land(land=False)
            self.assertEqual(hi["id"], hid)
            saw_accepted_stage.set()
            time.sleep(0.15)
            with self.ledger.tx() as c:
                handins.verdict(
                    c,
                    self.ledger,
                    {"handin_id": hid, "status": "landed", "landed_commit_sha": "c" * 40},
                    self.clock() + 10,
                )

        t = threading.Thread(target=staged_settle, daemon=True)
        t.start()
        t0 = time.monotonic()
        _, wait_res = self._run_json(
            "--agent", "waiter-1", "wait", "--handin", hid, "--interval", "0.03", "--max-interval", "0.05", "--timeout", "3"
        )
        elapsed = time.monotonic() - t0
        t.join(timeout=2)
        self.assertTrue(saw_accepted_stage.is_set())
        self.assertEqual(wait_res["data"]["status"], "landed")
        self.assertGreaterEqual(wait_res["data"]["polls"], 2)
        self.assertGreaterEqual(elapsed, 0.15)

        # Now insert 210 newer handins (both unlanded and landed) so older rows scroll past the 200-row global cap.
        _, take2 = self._run_json("--agent", "waiter-1", "take", "L-fnd-5", "--another")
        proof2 = self._write_proof("L-fnd-5", take2["data"]["gap"]["statement"])
        _, sub_unlanded = self._run_json("--agent", "waiter-1", "submit", "L-fnd-5", str(proof2), "--skip-local-check")
        unlanded_hid = sub_unlanded["data"]["id"]

        with self.ledger.tx() as c:
            base_ts = self.clock() + 100
            for idx in range(210):
                filler_id = f"hi_{idx:024x}"
                c.execute(
                    """INSERT INTO handins (
                         id, lease_id, unit_id, actor_id, login, agent_name, model, kind, path,
                         proof_sha256, statement_sha256, split_json, content_blob, status,
                         retry_count, created_at, judged_at
                       ) VALUES (?,?,?,?,?,?,?,?,?,?,?,NULL,'','rejected',0,?,?)""",
                    (
                        filler_id,
                        take2["data"]["lease"]["id"],
                        "L-fnd-5",
                        test_ledger.ALICE["id"],
                        test_ledger.ALICE["login"],
                        "waiter-1",
                        "claude-sonnet-5-5-high",
                        "check",
                        "lean/PEqualBQP/Outside/L_fnd_5.lean",
                        f"{idx:064x}",
                        "0" * 64,
                        base_ts + idx,
                        base_ts + idx,
                    ),
                )

        pub_client = DeskClient(self.origin)
        # Global 200-row view has scrolled past `hid` (landed)
        bulk = pub_client.request_json("/desk/handins", query={"limit": "200"}, auth=False)
        bulk_ids = {r["id"] for r in bulk["active"] + bulk["recent"]}
        self.assertNotIn(hid, bulk_ids)

        # Direct ?id=<hid> lookup finds the scrolled-past landed hand-in with attribution
        by_id_landed = pub_client.request_json("/desk/handins", query={"id": hid}, auth=False)
        self.assertEqual(len(by_id_landed["recent"]), 1)
        self.assertEqual(by_id_landed["recent"][0]["id"], hid)
        self.assertEqual(by_id_landed["recent"][0]["status"], "landed")
        self.assertEqual(by_id_landed["recent"][0]["login"], "alice")
        self.assertEqual(by_id_landed["recent"][0]["agent_name"], "waiter-1")

        # Direct ?id=<unlanded_hid> lookup preserves strict unlanded privacy (no login/actor_id/agent_name/model/content)
        by_id_unlanded = pub_client.request_json("/desk/handins", query={"id": unlanded_hid}, auth=False)
        self.assertEqual(len(by_id_unlanded["active"]), 1)
        row_u = by_id_unlanded["active"][0]
        self.assertEqual(row_u["status"], "queued")
        for forbidden in ("actor_id", "login", "agent_name", "model", "content_blob", "content"):
            self.assertNotIn(forbidden, row_u)

        # Direct ?id=<rejected_filler> also preserves privacy for rejected rows
        by_id_rej = pub_client.request_json("/desk/handins", query={"id": f"hi_{0:024x}"}, auth=False)
        self.assertEqual(len(by_id_rej["recent"]), 1)
        for forbidden in ("actor_id", "login", "agent_name", "model", "content_blob", "content"):
            self.assertNotIn(forbidden, by_id_rej["recent"][0])

        # pbqp wait --handin <hid> finds scrolled-past row immediately via ?id=<hid>
        _, wait_old = self._run_json(
            "--agent", "waiter-1", "wait", "--handin", hid, "--interval", "0.02", "--max-interval", "0.04", "--timeout", "1"
        )
        self.assertEqual(wait_old["data"]["status"], "landed")

    def test_03_poll_handin_falls_back_cleanly_on_older_server(self):
        seen_queries: list[dict] = []

        class LegacyServer(BaseHTTPRequestHandler):
            def do_GET(self):
                parsed = urlsplit(self.path)
                q = parse_qs(parsed.query)
                seen_queries.append(q)
                if "id" in q:
                    body = json.dumps({"error": "unknown handins filter"}).encode()
                    self.send_response(400)
                else:
                    body = json.dumps(
                        {
                            "schema": "pbqp-handins/1",
                            "counts": {"landed": 1},
                            "active": [],
                            "recent": [{"id": "hi_legacy_00000001", "unit_id": "L-fnd-1", "status": "landed"}],
                        }
                    ).encode()
                    self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            def log_message(self, format, *args):
                pass

        srv = HTTPServer(("127.0.0.1", 0), LegacyServer)
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        self.addCleanup(srv.shutdown)
        self.addCleanup(srv.server_close)
        legacy_origin = f"http://127.0.0.1:{srv.server_address[1]}"

        _, wait_res = self._run_json(
            "wait", "--handin", "hi_legacy_00000001", "--interval", "0.02", "--timeout", "1", origin=legacy_origin
        )
        self.assertEqual(wait_res["data"]["status"], "landed")
        self.assertEqual(len(seen_queries), 2)
        self.assertIn("id", seen_queries[0])
        self.assertEqual(seen_queries[1].get("limit"), ["200"])

    def test_04_file_lock_concurrent_state_last_handins_and_drop_not_resurrected_by_renew(self):
        self._mint_for(test_ledger.ALICE)

        # 1. File lock mutual exclusion sanity check across concurrent threads
        target_file = self.tmp / "counter.json"
        target_file.write_text("0", encoding="utf-8")

        def bump(_):
            with file_lock(target_file):
                cur = int(target_file.read_text(encoding="utf-8"))
                time.sleep(0.002)
                target_file.write_text(str(cur + 1), encoding="utf-8")

        with ThreadPoolExecutor(max_workers=8) as pool:
            list(pool.map(bump, range(32)))
        self.assertEqual(int(target_file.read_text(encoding="utf-8")), 32)

        # 2. Concurrent state updates: 8 parallel agent registrations must not lose any agent_models entry
        def reg_worker(idx: int):
            client = DeskClient(self.origin, agent_name=f"worker-{idx}")
            res = client.request_json(
                "/desk/agents", body={"agent_name": f"worker-{idx}", "model": f"model-{idx}"}, auth=True
            )
            from pbqp.verbs.auth import _record_agent_model

            _record_agent_model(self.origin, res["agent_name"], res["model"])

        with ThreadPoolExecutor(max_workers=8) as pool:
            list(pool.map(reg_worker, range(8)))

        st = load_origin_state(self.origin)
        self.assertEqual(len(st.get("agent_models", {})), 8)
        for i in range(8):
            self.assertEqual(st["agent_models"][f"worker-{i}"], f"model-{i}")

        # 3. Per-agent last_handins isolation
        _, t1 = self._run_json("--agent", "worker-1", "take", "L-fnd-1", "--another")
        _, t2 = self._run_json("--agent", "worker-2", "take", "L-fnd-2", "--another")
        p1 = self._write_proof("L-fnd-1", t1["data"]["gap"]["statement"])
        p2 = self._write_proof("L-fnd-2", t2["data"]["gap"]["statement"])
        _, s1 = self._run_json("--agent", "worker-1", "submit", "L-fnd-1", str(p1), "--skip-local-check")
        _, s2 = self._run_json("--agent", "worker-2", "submit", "L-fnd-2", str(p2), "--skip-local-check")
        hid1, hid2 = s1["data"]["id"], s2["data"]["id"]

        st_hi = load_origin_state(self.origin)
        self.assertEqual(st_hi["last_handins"]["worker-1"]["id"], hid1)
        self.assertEqual(st_hi["last_handins"]["worker-2"]["id"], hid2)

        # Unrelated worker-3 (not default agent, no submission) must NOT inherit worker-1/worker-2's handin
        rc3, err3 = self._run_json("--agent", "worker-3", "wait", expect_ok=False)
        self.assertEqual(rc3, 2)
        self.assertEqual(err3["refused"], "bad-request")

        # Land both handins; bare `pbqp --agent worker-1 wait` and `worker-2 wait` each resolve their OWN handin!
        self._judge_accept_and_optionally_land(land=True, commit_char="d")
        self._judge_accept_and_optionally_land(land=True, commit_char="e")
        _, w1 = self._run_json("--agent", "worker-1", "wait", "--interval", "0.02", "--timeout", "1")
        _, w2 = self._run_json("--agent", "worker-2", "wait", "--interval", "0.02", "--timeout", "1")
        self.assertEqual(w1["data"]["handin_id"], hid1)
        self.assertEqual(w2["data"]["handin_id"], hid2)

        # 4. Drop not resurrected by a stale/racing renew
        _, t4 = self._run_json("--agent", "worker-4", "take", "L-fnd-4", "--another")
        lid4 = t4["data"]["lease"]["id"]
        self.assertIsNotNone(load_lease(self.origin, "L-fnd-4"))

        # Simulate a stale renew whose /desk/beat returned BEFORE drop removed the local lease file
        orig_request_json = DeskClient.request_json

        def racing_beat(self_client, path, **kwargs):
            res = orig_request_json(self_client, path, **kwargs)
            if path == "/desk/beat":
                # Drop runs right after /desk/beat returns and deletes the local lease file
                self._run_json("--agent", "worker-4", "drop", "L-fnd-4", "--why", "no-time")
                self.assertIsNone(load_lease(self.origin, "L-fnd-4"))
            return res

        with patch.object(DeskClient, "request_json", racing_beat):
            self._run_json("--agent", "worker-4", "renew", "L-fnd-4")

        # Local lease file MUST stay deleted (NOT resurrected by the stale renew)!
        self.assertIsNone(load_lease(self.origin, "L-fnd-4"))
        self.assertFalse(lease_path(self.origin, "L-fnd-4").exists())

        # Concurrent doctrine cache updates preserve both files in seen_files
        def fetch_doc(name: str):
            client = DeskClient(self.origin)
            from pbqp.verbs import doctrine as v_doc

            class _Args:
                pass

            a = _Args()
            a.name = name
            a.line = None
            a.all = False
            v_doc.run_doctrine(a, client)

        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(fetch_doc, ["mindset", "truth"]))
        doc_cache = load_doctrine_cache(self.origin)
        self.assertIn("MINDSET", doc_cache["seen_files"])
        self.assertIn("TRUTH", doc_cache["seen_files"])
        self.assertTrue(origin_state_path(self.origin).with_name(origin_state_path(self.origin).name + ".lock").exists())

    def test_05_forecast_one_consistency_and_join_txt_endgame_range(self):
        self._mint_for(test_ledger.ALICE)

        # Standalone `pbqp forecast 1` -> 100%
        _, fc1 = self._run_json("forecast", "1")
        self.assertEqual(fc1["data"]["percent"], 100)

        # `pbqp submit ... --forecast 1` -> 100% (advance clock past 1h)
        self.clock.now += 4000
        _, t1 = self._run_json("take", "L-fnd-1")
        p1 = self._write_proof("L-fnd-1", t1["data"]["gap"]["statement"])
        _, sub1 = self._run_json("submit", "L-fnd-1", str(p1), "--skip-local-check", "--forecast", "1")
        self.assertTrue(sub1["data"]["forecast_recorded"])
        with self.ledger.tx() as c:
            latest_pct = c.execute("SELECT percent FROM forecasts ORDER BY at DESC LIMIT 1").fetchone()[0]
        self.assertEqual(latest_pct, 100)

        # `pbqp drop ... --forecast 1` -> 100% (advance clock past 1h, claim fresh lease, drop with --forecast 1)
        self.clock.now += 4000
        self._run_json("take", "L-fnd-2")
        _, dr1 = self._run_json("drop", "L-fnd-2", "--why", "no-time", "--forecast", "1")
        self.assertTrue(dr1["data"]["forecast_recorded"])
        with self.ledger.tx() as c:
            latest_pct2 = c.execute("SELECT percent FROM forecasts ORDER BY at DESC LIMIT 1").fetchone()[0]
        self.assertEqual(latest_pct2, 100)

        # Explicit "1%" still parses as 1%, "0" as 0%, "0.01" as 1%
        self.assertEqual(pbqp_work._parse_forecast_value("1")[1], 100)
        self.assertEqual(pbqp_work._parse_forecast_value("1%")[1], 1)
        self.assertEqual(pbqp_work._parse_forecast_value("0")[1], 0)
        self.assertEqual(pbqp_work._parse_forecast_value("0.01")[1], 1)

        # join.txt reports L-end-1..12 (no stale L-end-1..9)
        _, _, raw_join = DeskClient(self.origin).request_raw("/join.txt", auth=False, accept="text/plain")
        join_body = raw_join.decode("utf-8")
        self.assertIn("L-end-1..12", join_body)
        self.assertNotIn("L-end-1..9", join_body)

    def test_06_split_json_submit_and_remote_check_do_not_duplicate_lean_source(self):
        self._mint_for(test_ledger.ALICE)
        _, t1 = self._run_json("take", "L-fnd-1")
        stmt = t1["data"]["gap"]["statement"]
        lean_src = (
            "import PEqualBQP.Defs\n\n"
            f"theorem PEqualBQP.Outside.R_fnd_1_1 (h1 : True) (h2 : 1 = 1) : ({stmt}) := by\n"
            "  trivial\n"
        )
        split_file = self.tmp / "split.json"
        split_file.write_text(
            json.dumps(
                {
                    "pbqp_split": 1,
                    "parent": "L-fnd-1",
                    "children": ["True", "1 = 1"],
                    "lean": lean_src,
                }
            ),
            encoding="utf-8",
        )

        captured_bodies: list[dict] = []
        orig_req = DeskClient.request_json

        def spy_req(self_client, path, **kwargs):
            if path == "/desk/handin" and isinstance(kwargs.get("body"), dict):
                captured_bodies.append(dict(kwargs["body"]))
            return orig_req(self_client, path, **kwargs)

        with patch.object(DeskClient, "request_json", spy_req):
            _, rem = self._run_json("check", "L-fnd-1", str(split_file), "--reduce", "--remote")
            self.assertTrue(rem["data"]["valid_preflight"])
            _, sub = self._run_json("submit", "L-fnd-1", str(split_file), "--reduce", "--skip-local-check")
            self.assertEqual(sub["data"]["status"], "queued")

        self.assertEqual(len(captured_bodies), 2)
        for body in captured_bodies:
            self.assertEqual(body["content"], lean_src)
            self.assertNotIn("lean", body["split_json"])
            self.assertEqual(body["split_json"]["children"], ["True", "1 = 1"])

        # Verify server stored content_blob cleanly and did not duplicate lean inside split_json
        with self.ledger.tx() as c:
            row = c.execute("SELECT content_blob, split_json FROM handins WHERE id=?", (sub["data"]["id"],)).fetchone()
        self.assertEqual(row["content_blob"], lean_src)
        self.assertNotIn("lean", json.loads(row["split_json"]))


if __name__ == "__main__":
    unittest.main()
