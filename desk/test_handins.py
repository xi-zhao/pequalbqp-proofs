"""Comprehensive tests for Direct Hand-In Queue, Decoupled Judge Protocol, and Bot-Direct Landing (PR-04)."""

from contextlib import closing
from hashlib import sha256
import hmac
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import sqlite3
import statistics
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest.mock import patch
from wsgiref.simple_server import WSGIRequestHandler, make_server

from desk import auth, handins, public, test_ledger
from desk.ledger import DeskError, Ledger, WINDOW, digest
from desk.server import Application

ROOT = Path(__file__).resolve().parents[1]
CATALOG = test_ledger.CATALOG
RECEIPT_KEY = b"r" * 32
FLEET_KEY = b"f" * 32
JUDGE_KEY = b"j" * 40
START = 1_800_000_000

VALID_L_FND_1 = (
    "import PEqualBQP.Defs\n\n"
    "namespace PEqualBQP.Outside.L_fnd_1\n\n"
    "private lemma sk_helper_ok (x : ℕ) : x = x := rfl\n\n"
    "end PEqualBQP.Outside.L_fnd_1\n\n"
    "theorem PEqualBQP.Outside.L_fnd_1 : True := trivial\n"
)

VALID_L_FND_1_ALT = (
    "import PEqualBQP.Defs\n\n"
    "namespace PEqualBQP.Outside.L_fnd_1\n\n"
    "private lemma user_home_dir_ok : True := trivial\n\n"
    "end PEqualBQP.Outside.L_fnd_1\n\n"
    "theorem PEqualBQP.Outside.L_fnd_1 : True := PEqualBQP.Outside.L_fnd_1.user_home_dir_ok\n"
)

VALID_L_FND_2 = (
    "import PEqualBQP.Defs\n\n"
    "theorem PEqualBQP.Outside.L_fnd_2 : True := trivial\n"
)

VALID_L_END_8 = (
    "import PEqualBQP.Defs\n\n"
    "theorem PEqualBQP.Outside.L_end_8 : True := trivial\n"
)

VALID_R_FND_1_1 = (
    "import PEqualBQP.Defs\n\n"
    "theorem PEqualBQP.Outside.R_fnd_1_1 : True → True → True := by\n"
    "  intro h1 _\n"
    "  exact h1\n"
)


class _QuietHandler(WSGIRequestHandler):
    def log_message(self, *args):
        pass


def _load_worker_mod():
    spec = importlib.util.spec_from_file_location(
        "pbqp_judge_worker_test", ROOT / ".github" / "scripts" / "judge_worker.py"
    )
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _make_verdict(proof_sha256, statement_sha256, *, verdict="accepted", kind="check", reason_code=None, children=None, fact="ok", fix=""):
    kids = list(children or [])
    manifest = {"rests_on": [{"module": "PEqualBQP.Outside.L_fnd_1", "sha256": proof_sha256}], "defs": []} if verdict == "accepted" else None
    canon = json.dumps(
        {
            "schema": "pbqp-verdict/1",
            "verdict": verdict,
            "kind": kind,
            "proof_sha256": proof_sha256,
            "statement_sha256": statement_sha256,
            "reason_code": reason_code,
            "manifest": manifest,
            "children": kids,
        },
        separators=(",", ":"),
        sort_keys=True,
        ensure_ascii=False,
    ).encode("utf-8")
    return {
        "schema": "pbqp-verdict/1",
        "verdict": verdict,
        "kind": kind,
        "proof_sha256": proof_sha256,
        "statement_sha256": statement_sha256,
        "fingerprint": sha256(canon).hexdigest(),
        "reason_code": reason_code,
        "manifest": manifest,
        "children": kids,
        "fact": fact,
        "fix": fix,
    }


class HandinProtocolTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.db = self.tmp / "desk.sqlite"
        self.now = START
        self.ledger = Ledger(self.db, CATALOG, test_ledger.REPO, clock=lambda: self.now)
        self.app = Application(
            self.ledger,
            "test-cid",
            RECEIPT_KEY,
            lambda: self.now,
            fleet_key=FLEET_KEY,
            judge_key=JUDGE_KEY,
        )

    def _mint(self, actor, agent_name=None, model="test-model"):
        with self.ledger.tx() as c:
            tok = auth.mint(c, actor, self.now)
            if agent_name:
                auth.register_agent(c, actor, agent_name, model=model, has_model=True, now=self.now)
        return tok

    def _call(self, method, path, body=None, *, token=None, hmac_key=None, stamp=None, agent=None):
        route, _, query = path.partition("?")
        raw = json.dumps(body).encode("utf-8") if body is not None else b""
        env = {"REQUEST_METHOD": method, "PATH_INFO": route, "QUERY_STRING": query}
        if method == "POST":
            env.update(
                CONTENT_TYPE="application/json",
                CONTENT_LENGTH=str(len(raw)),
                **{"wsgi.input": io.BytesIO(raw)},
            )
        if token is not None:
            env["HTTP_AUTHORIZATION"] = "Bearer " + token
        if agent is not None:
            env["HTTP_X_PBQP_AGENT"] = agent
        if hmac_key is not None:
            ts = str(self.now if stamp is None else stamp)
            sig = hmac.new(hmac_key, ts.encode("ascii") + b"." + raw, sha256).hexdigest()
            env["HTTP_X_PBQP_TIMESTAMP"] = ts
            env["HTTP_X_PBQP_SIGNATURE"] = f"sha256={sig}"
        resp = []
        out = b"".join(self.app(env, lambda s, h: resp.append((int(s[:3]), dict(h)))))
        status, hdrs = resp[0]
        return status, hdrs, json.loads(out.decode("utf-8")) if out else None

    def _take(self, actor, uid, model="test-model"):
        with self.ledger.tx() as c:
            return self.ledger.next(c, actor, self.now, unit=uid, model=model)["lease"]

    def test_synchronous_file_guard_and_secret_screening(self):
        tok = self._mint(test_ledger.ALICE, agent_name="prover-1")
        lease = self._take(test_ledger.ALICE, "L-fnd-1")

        bad_cases = [
            ("sorry", "import PEqualBQP.Defs\ntheorem PEqualBQP.Outside.L_fnd_1 : True := by sorry\n", "sorry"),
            (
                "axiom",
                "import PEqualBQP.Defs\nnamespace PEqualBQP.Outside.L_fnd_1\naxiom bad : False\nend PEqualBQP.Outside.L_fnd_1\ntheorem PEqualBQP.Outside.L_fnd_1 : False := PEqualBQP.Outside.L_fnd_1.bad\n",
                "axiom",
            ),
            ("guard", "import Evil.Hacker\ntheorem PEqualBQP.Outside.L_fnd_1 : True := trivial\n", "guard"),
            (
                "no-theorem",
                "import PEqualBQP.Defs\nnamespace PEqualBQP.Outside.L_fnd_1\ndef x := 1\nend PEqualBQP.Outside.L_fnd_1\n",
                "no-theorem",
            ),
            ("too-big", VALID_L_FND_1 + ("-- " + "x" * 100 + "\n") * 1200, "too-big"),
            ("ghp-secret", VALID_L_FND_1 + "-- ghp_abcdefghijklmnop1234\n", "held-by-screen"),
            ("pat-secret", VALID_L_FND_1 + "-- github_pat_11AAAAAA_bbbbbbbbbbbb\n", "held-by-screen"),
            ("pem-secret", VALID_L_FND_1 + "-- -----BEGIN RSA PRIVATE KEY-----\n", "held-by-screen"),
        ]
        for label, src, expected_refused in bad_cases:
            with self.subTest(case=label):
                st, _, res = self._call(
                    "POST",
                    "/desk/handin",
                    {"lease": lease["id"], "unit": "L-fnd-1", "content": src},
                    token=tok,
                    agent="prover-1",
                )
                self.assertEqual(st, 422, (label, res))
                self.assertEqual(res["refused"], expected_refused)
                self.assertTrue(res["fact"])
                self.assertTrue(res["fix"])

        # Body > 256 KiB hits 413 at HTTP envelope gate
        st413, _, _ = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease["id"], "unit": "L-fnd-1", "content": "a" * (257 * 1024)},
            token=tok,
        )
        self.assertEqual(st413, 413)

        # Valid proof with Lean identifiers like sk_helper_ok succeeds cleanly; lease remains live
        st_ok, _, res_ok = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease["id"], "unit": "L-fnd-1", "content": VALID_L_FND_1, "forecast": 75},
            token=tok,
            agent="prover-1",
        )
        self.assertEqual(st_ok, 201)
        self.assertRegex(res_ok["id"], r"^hi_[0-9a-f]{24}$")
        self.assertEqual(res_ok["status"], "queued")
        self.assertEqual(res_ok["path"], "lean/PEqualBQP/Outside/L_fnd_1.lean")
        self.assertEqual(res_ok["queue_position"], 1)
        self.assertTrue(res_ok["forecast_recorded"])
        self.assertEqual(res_ok["forecast_points"], 2)

        # Lease stays live after hand-in so contributor can beat or fix upon rejection
        st_lease, _, lease_view = self._call("GET", f"/desk/lease?id={lease['id']}", token=tok)
        self.assertEqual(st_lease, 200)
        self.assertTrue(lease_view["live"])

    def test_idempotency_seen_before_task_settled_and_no_live_lease(self):
        tok_a = self._mint(test_ledger.ALICE)
        tok_b = self._mint(test_ledger.BOB)
        lease_a = self._take(test_ledger.ALICE, "L-fnd-1")

        # Missing/foreign/expired lease -> 409 no-live-lease
        st_bad_lease, _, r_bad = self._call(
            "POST",
            "/desk/handin",
            {"lease": "0" * 32, "unit": "L-fnd-1", "content": VALID_L_FND_1},
            token=tok_a,
        )
        self.assertEqual((st_bad_lease, r_bad["refused"]), (409, "no-live-lease"))

        st_foreign, _, r_foreign = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease_a["id"], "unit": "L-fnd-1", "content": VALID_L_FND_1},
            token=tok_b,
        )
        self.assertEqual((st_foreign, r_foreign["refused"]), (409, "no-live-lease"))

        # Initial submit -> 201
        st1, _, res1 = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease_a["id"], "unit": "L-fnd-1", "content": VALID_L_FND_1},
            token=tok_a,
        )
        self.assertEqual(st1, 201)

        # Idempotent re-submit -> 200 with exact same id, no duplicate
        st_dup, _, res_dup = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease_a["id"], "unit": "L-fnd-1", "content": VALID_L_FND_1},
            token=tok_a,
        )
        self.assertEqual(st_dup, 200)
        self.assertEqual(res_dup["id"], res1["id"])

        # Claim and reject res1
        _, _, c1 = self._call("POST", "/desk/judge/claim", {"worker_id": "w1"}, hmac_key=JUDGE_KEY)
        self.assertTrue(c1["claimed"])
        rej_v = _make_verdict(c1["handin"]["proof_sha256"], c1["handin"]["statement_sha256"], verdict="rejected", reason_code="kernel", fact="type mismatch")
        self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": res1["id"], "claim_token": c1["handin"]["claim_token"], "status": "rejected", "verdict": rej_v},
            hmac_key=JUDGE_KEY,
        )

        # Idempotent re-submit even after rejection still returns 200 with existing record
        st_dup2, _, res_dup2 = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease_a["id"], "unit": "L-fnd-1", "content": VALID_L_FND_1},
            token=tok_a,
        )
        self.assertEqual((st_dup2, res_dup2["id"], res_dup2["status"]), (200, res1["id"], "rejected"))

        # Expire Alice's lease, Bob takes a new lease and tries submitting identical rejected bytes -> 409 seen-before
        self.now += WINDOW + 10
        lease_b = self._take(test_ledger.BOB, "L-fnd-1")
        st_seen, _, r_seen = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease_b["id"], "unit": "L-fnd-1", "content": VALID_L_FND_1},
            token=tok_b,
        )
        self.assertEqual((st_seen, r_seen["refused"]), (409, "seen-before"))

        # Bob submits fresh bytes, accepted & landed -> subsequent submit hits 409 task-settled
        st2, _, res2 = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease_b["id"], "unit": "L-fnd-1", "content": VALID_L_FND_1_ALT},
            token=tok_b,
        )
        self.assertEqual(st2, 201)
        _, _, c2 = self._call("POST", "/desk/judge/claim", {"worker_id": "w1"}, hmac_key=JUDGE_KEY)
        acc_v = _make_verdict(c2["handin"]["proof_sha256"], c2["handin"]["statement_sha256"], verdict="accepted")
        self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": res2["id"], "claim_token": c2["handin"]["claim_token"], "status": "accepted", "verdict": acc_v},
            hmac_key=JUDGE_KEY,
        )
        self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": res2["id"], "status": "landed", "landed_commit_sha": "a" * 40},
            hmac_key=JUDGE_KEY,
        )

        lease_c = self._take({"id": 33, "login": "carol"}, "L-fnd-2")
        tok_c = self._mint({"id": 33, "login": "carol"})
        st_settled, _, r_settled = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease_a["id"], "unit": "L-fnd-1", "content": "import PEqualBQP.Defs\ntheorem PEqualBQP.Outside.L_fnd_1 : True := True.intro\n"},
            token=tok_a,
        )
        self.assertEqual((st_settled, r_settled["refused"]), (409, "task-settled"))
        # Clean up unused vars check
        self.assertTrue(tok_c and lease_c)

    def test_judge_state_machine_crash_reclaim_fault_retries_and_conflicts(self):
        tok = self._mint(test_ledger.ALICE)
        lease = self._take(test_ledger.ALICE, "L-fnd-1")
        _, _, sub = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease["id"], "unit": "L-fnd-1", "content": VALID_L_FND_1},
            token=tok,
        )
        hid = sub["id"]

        # Cannot jump from queued -> accepted or landed
        v_acc = _make_verdict(sub["proof_sha256"], sub["statement_sha256"], verdict="accepted")
        self.assertEqual(
            self._call("POST", "/desk/judge/verdict", {"handin_id": hid, "status": "accepted", "verdict": v_acc}, hmac_key=JUDGE_KEY)[0],
            409,
        )

        # Claim with lease_s=30 (clamped to 60s)
        _, _, c1 = self._call("POST", "/desk/judge/claim", {"worker_id": "worker-1", "lease_s": 30}, hmac_key=JUDGE_KEY)
        self.assertTrue(c1["claimed"])
        self.assertEqual(c1["handin"]["claim_expires_at"], self.now + 60)
        tok1 = c1["handin"]["claim_token"]

        # Empty queue while judging
        self.assertEqual(
            self._call("POST", "/desk/judge/claim", {"worker_id": "worker-2"}, hmac_key=JUDGE_KEY)[2],
            {"claimed": False},
        )

        # Crash reclaim after expiry (increments retry_count=1; lease_s=99999 clamped to 5400s)
        self.now += 60
        _, _, c2 = self._call("POST", "/desk/judge/claim", {"worker_id": "worker-2", "lease_s": 99999}, hmac_key=JUDGE_KEY)
        self.assertTrue(c2["claimed"])
        self.assertEqual(c2["handin"]["id"], hid)
        self.assertEqual(c2["handin"]["claim_expires_at"], self.now + 5400)
        tok2 = c2["handin"]["claim_token"]
        self.assertNotEqual(tok1, tok2)

        # Stale worker-1 claim_token rejected with 409
        self.assertEqual(
            self._call(
                "POST",
                "/desk/judge/verdict",
                {"handin_id": hid, "claim_token": tok1, "status": "accepted", "verdict": v_acc},
                hmac_key=JUDGE_KEY,
            )[0],
            409,
        )

        # Fault 1 -> auto-requeues (retry_count=2 after reclaim incremented to 1)
        v_fault1 = _make_verdict(sub["proof_sha256"], sub["statement_sha256"], verdict="fault", fact="oom 1", fix="retry")
        st_f1, _, r_f1 = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": hid, "claim_token": tok2, "status": "fault", "verdict": v_fault1},
            hmac_key=JUDGE_KEY,
        )
        self.assertEqual(st_f1, 200)
        self.assertEqual((r_f1["status"], r_f1["retry_count"], r_f1["requeued"]), ("queued", 2, True))

        # Fault 2 -> terminal fault (retry_count=2, requeued=False)
        _, _, c3 = self._call("POST", "/desk/judge/claim", {"worker_id": "worker-3"}, hmac_key=JUDGE_KEY)
        v_fault2 = _make_verdict(sub["proof_sha256"], sub["statement_sha256"], verdict="fault", fact="oom 2", fix="inspect")
        st_f2, _, r_f2 = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": hid, "claim_token": c3["handin"]["claim_token"], "status": "fault", "verdict": v_fault2},
            hmac_key=JUDGE_KEY,
        )
        self.assertEqual((st_f2, r_f2["status"], r_f2["retry_count"], r_f2["requeued"]), (200, "fault", 2, False))

        # Terminal fault cannot transition to accepted, and conflicting fault digest returns 409
        self.assertEqual(
            self._call(
                "POST",
                "/desk/judge/verdict",
                {"handin_id": hid, "status": "accepted", "verdict": v_acc},
                hmac_key=JUDGE_KEY,
            )[0],
            409,
        )
        v_fault_diff = _make_verdict(sub["proof_sha256"], sub["statement_sha256"], verdict="fault", fact="other", fix="inspect")
        v_fault_diff["manifest"] = {"rests_on": [], "defs": []}
        self.assertEqual(
            self._call(
                "POST",
                "/desk/judge/verdict",
                {"handin_id": hid, "status": "fault", "verdict": v_fault_diff},
                hmac_key=JUDGE_KEY,
            )[0],
            409,
        )
        # Idempotent replay of exact terminal fault succeeds 200
        self.assertEqual(
            self._call(
                "POST",
                "/desk/judge/verdict",
                {"handin_id": hid, "status": "fault", "verdict": v_fault2},
                hmac_key=JUDGE_KEY,
            )[0],
            200,
        )

    def test_judge_key_isolation_and_fail_closed_503(self):
        # Constructor rejects short or colliding keys
        with self.assertRaises(ValueError):
            Application(self.ledger, "cid", RECEIPT_KEY, judge_key=b"short")
        with self.assertRaises(ValueError):
            Application(self.ledger, "cid", RECEIPT_KEY, judge_key=RECEIPT_KEY)
        with self.assertRaises(ValueError):
            Application(self.ledger, "cid", RECEIPT_KEY, fleet_key=FLEET_KEY, judge_key=FLEET_KEY)

        # Disabled judge_key -> 503
        disabled = Application(self.ledger, "cid", RECEIPT_KEY, lambda: self.now)
        raw = json.dumps({"worker_id": "w"}).encode()
        ts = str(self.now)
        sig = hmac.new(JUDGE_KEY, ts.encode() + b"." + raw, sha256).hexdigest()
        env = {
            "REQUEST_METHOD": "POST",
            "PATH_INFO": "/desk/judge/claim",
            "QUERY_STRING": "",
            "CONTENT_TYPE": "application/json",
            "CONTENT_LENGTH": str(len(raw)),
            "wsgi.input": io.BytesIO(raw),
            "HTTP_X_PBQP_TIMESTAMP": ts,
            "HTTP_X_PBQP_SIGNATURE": f"sha256={sig}",
        }
        res503 = []
        disabled(env, lambda s, h: res503.append(int(s[:3])))
        self.assertEqual(res503[0], 503)

        # Receipt key & Fleet key rejected with 401 on /desk/judge/*
        for bad_key in (RECEIPT_KEY, FLEET_KEY):
            self.assertEqual(
                self._call("POST", "/desk/judge/claim", {"worker_id": "w1"}, hmac_key=bad_key)[0],
                401,
            )
            self.assertEqual(
                self._call("POST", "/desk/judge/verdict", {"handin_id": "hi_0123456789abcdef01234567", "status": "accepted"}, hmac_key=bad_key)[0],
                401,
            )
        # Stale timestamp rejected with 401
        self.assertEqual(
            self._call("POST", "/desk/judge/claim", {"worker_id": "w1"}, hmac_key=JUDGE_KEY, stamp=self.now - 301)[0],
            401,
        )
        # Judge key rejected with 401 on /desk/receipts and /desk/fleet/heartbeat
        self.assertEqual(
            self._call("POST", "/desk/receipts", {"kind": "seen"}, hmac_key=JUDGE_KEY)[0],
            401,
        )
        self.assertEqual(
            self._call("POST", "/desk/fleet/heartbeat", {"seat_id": "s1", "role": "prover", "model": "m", "status": "working"}, hmac_key=JUDGE_KEY)[0],
            401,
        )

    def test_public_privacy_head_stats_reduction_and_refute(self):
        tok = self._mint(test_ledger.ALICE, agent_name="sub-agent-9", model="claude-test")
        lease_r = self._take(test_ledger.ALICE, "L-fnd-1", model="claude-test")
        st_r, _, sub_r = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease_r["id"], "unit": "L-fnd-1", "kind": "reduce", "content": VALID_R_FND_1_1},
            token=tok,
            agent="sub-agent-9",
        )
        self.assertEqual(st_r, 201)
        self.assertEqual(sub_r["path"], "lean/PEqualBQP/Outside/R_fnd_1_1.lean")

        # While queued: /desk/handins hides content_blob, lease_id, claim_token, and actor login!
        st_pub, hdrs_pub, pub = self._call("GET", "/desk/handins")
        self.assertEqual(st_pub, 200)
        self.assertEqual(hdrs_pub.get("Access-Control-Allow-Origin"), "*")
        self.assertEqual(pub["schema"], "pbqp-handins/1")
        self.assertEqual(pub["counts"]["queued"], 1)
        raw_pub = json.dumps(pub)
        self.assertNotIn(VALID_R_FND_1_1, raw_pub)
        self.assertNotIn(lease_r["id"], raw_pub)
        self.assertNotIn("alice", raw_pub)
        self.assertNotIn("sub-agent-9", raw_pub)

        # /desk/head and /desk/data/head.json reflect handin queue and invalidate on state changes
        _, _, head_q = self._call("GET", "/desk/head")
        self.assertEqual(head_q["counters"]["handins_queued"], 1)
        self.assertEqual(head_q["handin_queue"]["queued"], 1)
        _, _, export_q = self._call("GET", "/desk/data/head.json")
        self.assertEqual(export_q["counters"]["handins_queued"], 1)

        _, _, cr = self._call("POST", "/desk/judge/claim", {"worker_id": "w1"}, hmac_key=JUDGE_KEY)
        _, _, head_j = self._call("GET", "/desk/head")
        self.assertEqual(head_j["counters"]["handins_judging"], 1)
        self.assertEqual(head_j["counters"]["handins_queued"], 0)
        self.assertNotIn(cr["handin"]["claim_token"], json.dumps(self._call("GET", "/desk/handins")[2]))

        v_red = _make_verdict(
            cr["handin"]["proof_sha256"],
            cr["handin"]["statement_sha256"],
            verdict="accepted",
            kind="reduce",
            children=["True", "1 = 1"],
        )
        self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": sub_r["id"], "claim_token": cr["handin"]["claim_token"], "status": "accepted", "verdict": v_red},
            hmac_key=JUDGE_KEY,
        )
        st_land_r, _, res_land_r = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": sub_r["id"], "status": "landed", "landed_commit_sha": "1" * 40},
            hmac_key=JUDGE_KEY,
        )
        self.assertEqual(st_land_r, 200)
        self.assertEqual((res_land_r["points"], res_land_r["reason"]), (0, "awaiting_composition"))

        # Verify children persisted in verdict_json for PR-05
        with self.ledger.tx() as c:
            stored_v = json.loads(c.execute("SELECT verdict_json FROM handins WHERE id=?", (sub_r["id"],)).fetchone()[0])
            self.assertEqual(stored_v["children"], ["True", "1 = 1"])

        # Refute hand-in on twin unit L-end-8
        lease_e = self._take(test_ledger.BOB, "L-end-8", model="refuter-1")
        tok_b = self._mint(test_ledger.BOB)
        _, _, sub_e = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease_e["id"], "unit": "L-end-8", "kind": "refute", "content": VALID_L_END_8},
            token=tok_b,
        )
        _, _, ce = self._call("POST", "/desk/judge/claim", {"worker_id": "w1"}, hmac_key=JUDGE_KEY)
        v_ref = _make_verdict(ce["handin"]["proof_sha256"], ce["handin"]["statement_sha256"], verdict="accepted", kind="refute")
        self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": sub_e["id"], "claim_token": ce["handin"]["claim_token"], "status": "accepted", "verdict": v_ref},
            hmac_key=JUDGE_KEY,
        )
        self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": sub_e["id"], "status": "landed", "landed_commit_sha": "2" * 40},
            hmac_key=JUDGE_KEY,
        )

        _, _, stats = self._call("GET", "/desk/stats")
        self.assertEqual(
            set(stats.keys()),
            {"schema", "proof_points", "forecast_points", "season", "units", "by_status", "contributions", "points"},
        )
        self.assertEqual(stats["contributions"], 2)
        self.assertEqual(stats["proof_points"], lease_e["price"])
        self.assertEqual(stats["by_status"]["landed"], 1)

        _, _, head_l = self._call("GET", "/desk/head")
        self.assertEqual(head_l["counters"]["landed_via_handin"], 2)
        self.assertEqual(head_l["counters"]["refuted"], 1)
        _, _, export_l = self._call("GET", "/desk/data/head.json")
        self.assertEqual(export_l["counters"]["landed_via_handin"], 2)

    def test_door_time_race_both_landing_orders(self):
        for reverse_land_order in (False, True):
            with self.subTest(reverse_land_order=reverse_land_order), tempfile.TemporaryDirectory() as td:
                clock = [START]
                ledger = Ledger(Path(td) / "race.sqlite", CATALOG, test_ledger.REPO, clock=lambda: clock[0])
                app = Application(ledger, "cid", RECEIPT_KEY, lambda: clock[0], judge_key=JUDGE_KEY)

                def call(method, path, body=None, *, token=None, judge=False):
                    raw = json.dumps(body).encode() if body is not None else b""
                    env = {"REQUEST_METHOD": method, "PATH_INFO": path, "QUERY_STRING": ""}
                    if method == "POST":
                        env.update(CONTENT_TYPE="application/json", CONTENT_LENGTH=str(len(raw)), **{"wsgi.input": io.BytesIO(raw)})
                    if token:
                        env["HTTP_AUTHORIZATION"] = "Bearer " + token
                    if judge:
                        ts = str(clock[0])
                        sig = hmac.new(JUDGE_KEY, ts.encode() + b"." + raw, sha256).hexdigest()
                        env["HTTP_X_PBQP_TIMESTAMP"] = ts
                        env["HTTP_X_PBQP_SIGNATURE"] = f"sha256={sig}"
                    resp = []
                    out = b"".join(app(env, lambda s, h: resp.append(int(s[:3]))))
                    return resp[0], json.loads(out.decode())

                with ledger.tx() as c:
                    tok_a = auth.mint(c, test_ledger.ALICE, clock[0])
                    tok_b = auth.mint(c, test_ledger.BOB, clock[0])
                    la = ledger.next(c, test_ledger.ALICE, clock[0], unit="L-fnd-1", model="alice-m")["lease"]

                # Alice submits H1 at t=START+100 (door time)
                clock[0] = START + 100
                st1, h1 = call("POST", "/desk/handin", {"lease": la["id"], "unit": "L-fnd-1", "content": VALID_L_FND_1}, token=tok_a)
                self.assertEqual(st1, 201)

                # Alice's lease lapses while H1 is still queued/in-flight; Bob takes L2 and submits H2 at t=START+WINDOW+10
                clock[0] = START + WINDOW + 10
                with ledger.tx() as c:
                    lb = ledger.next(c, test_ledger.BOB, clock[0], unit="L-fnd-1", model="bob-m")["lease"]
                st2, h2 = call("POST", "/desk/handin", {"lease": lb["id"], "unit": "L-fnd-1", "content": VALID_L_FND_1_ALT}, token=tok_b)
                self.assertEqual(st2, 201)

                # Claim and accept both (H1 claimed first due to FIFO, then H2 claimed)
                _, c1 = call("POST", "/desk/judge/claim", {"worker_id": "w1"}, judge=True)
                _, c2 = call("POST", "/desk/judge/claim", {"worker_id": "w2"}, judge=True)
                self.assertEqual((c1["handin"]["id"], c2["handin"]["id"]), (h1["id"], h2["id"]))

                for cl in (c1, c2):
                    hi = cl["handin"]
                    v = _make_verdict(hi["proof_sha256"], hi["statement_sha256"], verdict="accepted")
                    call("POST", "/desk/judge/verdict", {"handin_id": hi["id"], "claim_token": hi["claim_token"], "status": "accepted", "verdict": v}, judge=True)

                if reverse_land_order:
                    # H2 lands first, then H1 lands -> earliest door time (H1) MUST still win!
                    call("POST", "/desk/judge/verdict", {"handin_id": h2["id"], "status": "landed", "landed_commit_sha": "b" * 40, "landed_at": clock[0] + 5}, judge=True)
                    _, r1 = call("POST", "/desk/judge/verdict", {"handin_id": h1["id"], "status": "landed", "landed_commit_sha": "a" * 40, "landed_at": clock[0] + 10}, judge=True)
                    self.assertEqual((r1["points"], r1["reason"]), (65, "leased"))
                else:
                    _, r1 = call("POST", "/desk/judge/verdict", {"handin_id": h1["id"], "status": "landed", "landed_commit_sha": "a" * 40, "landed_at": clock[0] + 5}, judge=True)
                    _, r2 = call("POST", "/desk/judge/verdict", {"handin_id": h2["id"], "status": "landed", "landed_commit_sha": "b" * 40, "landed_at": clock[0] + 10}, judge=True)
                    self.assertEqual((r1["points"], r1["reason"]), (65, "leased"))
                    self.assertEqual((r2["points"], r2["reason"]), (0, "surplus_handin"))

                with ledger.tx() as c:
                    board = ledger.leaderboard(c)
                    self.assertEqual(board["total_points"], 65)
                    self.assertEqual(len(board["contributions"]), 1)
                    self.assertEqual(board["contributions"][0]["handin_id"], h1["id"])
                    self.assertEqual(board["contributions"][0]["login"], "alice")
                    h2_row = c.execute("SELECT status, reason_code FROM handins WHERE id=?", (h2["id"],)).fetchone()
                    self.assertEqual((h2_row["status"], h2_row["reason_code"]), ("landed", "surplus_handin"))

    def test_lossless_migration_from_legacy_contributions_schema(self):
        with tempfile.TemporaryDirectory() as td:
            db_path = Path(td) / "legacy.sqlite"
            legacy = sqlite3.connect(db_path)
            legacy.executescript(
                """
                CREATE TABLE season (id INTEGER PRIMARY KEY CHECK(id=1), repo TEXT NOT NULL, starts_at INTEGER NOT NULL);
                CREATE TABLE leases (
                  id TEXT PRIMARY KEY, unit_id TEXT NOT NULL, actor_id INTEGER NOT NULL, login TEXT NOT NULL,
                  model TEXT NOT NULL, price INTEGER NOT NULL, goal TEXT NOT NULL, issued_at INTEGER NOT NULL,
                  expires_at INTEGER NOT NULL, ended INTEGER, reason TEXT
                );
                CREATE TABLE receipts (
                  kind TEXT NOT NULL, pr INTEGER NOT NULL, head TEXT NOT NULL, base TEXT NOT NULL,
                  path TEXT NOT NULL, unit_id TEXT NOT NULL, payload TEXT NOT NULL, PRIMARY KEY(kind,pr,head,base)
                );
                CREATE TABLE contributions (
                  pr INTEGER PRIMARY KEY, unit_id TEXT NOT NULL, path TEXT NOT NULL UNIQUE, actor_id INTEGER NOT NULL,
                  login TEXT NOT NULL, head TEXT NOT NULL, merge_sha TEXT NOT NULL, run_id INTEGER NOT NULL,
                  merged_at INTEGER NOT NULL, reduction INTEGER NOT NULL, points INTEGER NOT NULL,
                  reason TEXT NOT NULL, lease_id TEXT, model TEXT
                );
                CREATE UNIQUE INDEX single_paid_claim ON contributions(lease_id) WHERE points>0;
                """
            )
            uid = "L-fnd-2"
            goal = digest(next(u["statement"] for u in CATALOG if u["id"] == uid))
            lid = "a" * 32
            legacy_path = "lean/PEqualBQP/Outside/L_fnd_2.lean"
            legacy.execute("INSERT INTO season VALUES (1, ?, ?)", (test_ledger.REPO, START - 1000))
            legacy.execute(
                "INSERT INTO leases VALUES (?,?,?,?,?,?,?,?,?,NULL,NULL)",
                (lid, uid, 12, "alice", "legacy-m", 65, goal, START, START + WINDOW),
            )
            acc = {
                "kind": "accepted",
                "repo": test_ledger.REPO,
                "pr": 7,
                "head": "1" * 40,
                "base": "2" * 40,
                "actor_id": 12,
                "login": "alice",
                "path": legacy_path,
                "sha256": "3" * 64,
                "unit": uid,
                "run_id": 107,
                "head_seen_at": START + 5,
                "statement_sha256": goal,
                "environment": "e" * 64,
            }
            mrg = {
                "kind": "merged",
                "repo": test_ledger.REPO,
                "pr": 7,
                "head": "1" * 40,
                "base": "2" * 40,
                "actor_id": 12,
                "login": "alice",
                "path": legacy_path,
                "sha256": "3" * 64,
                "merge_sha": "4" * 40,
                "opened_at": START + 5,
                "merged_at": START + 50,
                "lease_id": lid,
                "run_id": 207,
            }
            legacy.execute("INSERT INTO receipts VALUES ('accepted',7,?,?,?,?,?)", ("1" * 40, "2" * 40, legacy_path, uid, json.dumps(acc)))
            legacy.execute("INSERT INTO receipts VALUES ('merged',7,?,?,?,?,?)", ("1" * 40, "2" * 40, legacy_path, uid, json.dumps(mrg)))
            legacy.execute(
                "INSERT INTO contributions VALUES (7,?,?,?,?,?,?,107,?,0,65,'leased',?,'legacy-m')",
                (uid, legacy_path, 12, "alice", "1" * 40, "4" * 40, START + 50, lid),
            )
            legacy.commit()
            legacy.close()

            # Opening Ledger runs idempotent migration and preserves legacy PR row verbatim
            migrated = Ledger(db_path, CATALOG, test_ledger.REPO)
            migrated = Ledger(db_path, CATALOG, test_ledger.REPO)
            with migrated.tx() as c:
                row = c.execute("SELECT * FROM contributions WHERE pr=7").fetchone()
                self.assertEqual(row["contribution_id"], "pr:7")
                self.assertIsNone(row["handin_id"])
                self.assertIsNone(row["agent_name"])
                board = migrated.leaderboard(c)
                self.assertEqual(len(board["contributions"]), 1)
                pr_entry = board["contributions"][0]
                self.assertNotIn("handin_id", pr_entry)
                self.assertNotIn("agent_name", pr_entry)
                self.assertEqual(set(pr_entry.keys()), {
                    "pr", "unit_id", "path", "actor_id", "login", "model", "head", "merge_sha",
                    "run_id", "merged_at", "points", "reason", "base", "lease_price",
                    "proof_sha256", "statement_sha256", "merge_run_id",
                })

    def test_end_to_end_judge_worker_local_dry_run_and_agent_live_cross_validation(self):
        # 1. Seed one legacy PR row + submit and judge one direct hand-in via judge_worker.py against live loopback HTTP
        live_now = int(time.time())
        live_db = self.tmp / "live_e2e.sqlite"
        live_ledger = Ledger(live_db, CATALOG, test_ledger.REPO, clock=lambda: live_now - 3600)
        live_app = Application(
            live_ledger,
            "test-cid",
            RECEIPT_KEY,
            lambda: live_now,
            fleet_key=FLEET_KEY,
            judge_key=JUDGE_KEY,
        )

        def call_live(method, path, body=None, *, token=None, agent=None):
            raw = json.dumps(body).encode("utf-8") if body is not None else b""
            env = {"REQUEST_METHOD": method, "PATH_INFO": path, "QUERY_STRING": ""}
            if method == "POST":
                env.update(
                    CONTENT_TYPE="application/json",
                    CONTENT_LENGTH=str(len(raw)),
                    **{"wsgi.input": io.BytesIO(raw)},
                )
            if token:
                env["HTTP_AUTHORIZATION"] = "Bearer " + token
            if agent:
                env["HTTP_X_PBQP_AGENT"] = agent
            resp = []
            out = b"".join(live_app(env, lambda s, h: resp.append(int(s[:3]))))
            return resp[0], json.loads(out.decode("utf-8"))

        with live_ledger.tx() as c:
            tok = auth.mint(c, test_ledger.BOB, live_now)
            auth.register_agent(c, test_ledger.BOB, "goat-worker-1", model="claude-opus", has_model=True, now=live_now)
            l_pr = live_ledger.next(c, test_ledger.ALICE, live_now, unit="L-fnd-2", model="pr-model")["lease"]
            a_pr, m_pr = self._receipt_pair("L-fnd-2", l_pr["id"], test_ledger.ALICE, pr=42, base_ts=live_now)
            live_ledger.receipt(c, a_pr)
            live_ledger.receipt(c, m_pr)
            lease = live_ledger.next(c, test_ledger.BOB, live_now, unit="L-fnd-1", model="claude-opus")["lease"]

        st_sub, sub = call_live(
            "POST",
            "/desk/handin",
            {"lease": lease["id"], "unit": "L-fnd-1", "content": VALID_L_FND_1},
            token=tok,
            agent="goat-worker-1",
        )
        self.assertEqual(st_sub, 201)

        # Build a temporary checker tree with stubbed check-lean.mjs + real file-guard.py & checker_entry.py
        checker_root = self.tmp / "checker_repo"
        (checker_root / "tools").mkdir(parents=True)
        (checker_root / "lean" / "PEqualBQP" / "Outside").mkdir(parents=True)
        (checker_root / "lean" / "PEqualBQP" / "Defs").mkdir(parents=True)
        (checker_root / "lean" / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
        (checker_root / "lean" / "lakefile.toml").write_text('name = "pequalbqp"\n', encoding="utf-8")
        (checker_root / "lean" / "lake-manifest.json").write_text("{}\n", encoding="utf-8")
        (checker_root / "lean" / "PEqualBQP" / "Defs.lean").write_text("-- defs\n", encoding="utf-8")
        for fn in ("file-guard.py", "checker_entry.py"):
            (checker_root / "tools" / fn).write_text((ROOT / "tools" / fn).read_text(encoding="utf-8"), encoding="utf-8")
        (checker_root / "tools" / "check-lean.mjs").write_text(
            "const m = JSON.stringify({rests_on:[{module:'PEqualBQP.Outside.L_fnd_1',sha256:'a'.repeat(64)}],defs:[]});\n"
            "console.log('MANIFEST ' + m);\n"
            "console.log('ACCEPTED (check): PEqualBQP.Outside.L_fnd_1; axioms [propext]');\n",
            encoding="utf-8",
        )

        worker_script = ROOT / ".github" / "scripts" / "judge_worker.py"
        work_dir = self.tmp / "worker_out"
        verdict_file = work_dir / "verdict.json"

        with make_server("127.0.0.1", 0, live_app, handler_class=_QuietHandler) as srv:
            port = srv.server_port
            th = threading.Thread(target=srv.serve_forever, daemon=True)
            th.start()
            try:
                desk_url = f"http://127.0.0.1:{port}/desk"
                wenv = {**os.environ, "PBQP_DESK_URL": desk_url, "PBQP_JUDGE_KEY": JUDGE_KEY.decode("utf-8")}

                p_claim = subprocess.run(
                    [sys.executable, "-I", str(worker_script), "claim", "--out-dir", str(work_dir)],
                    capture_output=True, text=True, env=wenv, check=True,
                )
                claimed = json.loads(p_claim.stdout)
                self.assertTrue(claimed["claimed"])
                self.assertEqual(claimed["handin"]["id"], sub["id"])

                p_chk = subprocess.run(
                    [
                        sys.executable, "-I", str(worker_script), "run-checker",
                        "--handin-json", str(work_dir / "handin.json"),
                        "--local", "--repo-root", str(checker_root),
                        "--out-verdict", str(verdict_file),
                    ],
                    capture_output=True, text=True, env=os.environ, check=True,
                )
                v_out = json.loads(p_chk.stdout)
                self.assertEqual((v_out["schema"], v_out["verdict"]), ("pbqp-verdict/1", "accepted"))

                p_rep = subprocess.run(
                    [
                        sys.executable, "-I", str(worker_script), "report-verdict",
                        "--handin-id", sub["id"],
                        "--claim-token", claimed["handin"]["claim_token"],
                        "--verdict-file", str(verdict_file),
                    ],
                    capture_output=True, text=True, env=wenv, check=True,
                )
                self.assertEqual(json.loads(p_rep.stdout)["status"], "accepted")

                p_land = subprocess.run(
                    [
                        sys.executable, "-I", str(worker_script), "land",
                        "--handin-json", str(work_dir / "handin.json"),
                        "--proof-file", str(work_dir / "proof.lean"),
                        "--verdict-file", str(verdict_file),
                        "--dry-run-land",
                    ],
                    capture_output=True, text=True, env=wenv, check=True,
                )
                land_res = json.loads(p_land.stdout)
                self.assertTrue(land_res["landed"])
                self.assertEqual(land_res["desk"]["points"], 65)
                self.assertEqual(land_res["desk"]["reason"], "leased")
            finally:
                srv.shutdown()
                th.join()

        # Verify /desk/leaderboard, /desk/head, /desk/stats, and /desk/handins
        _, board = call_live("GET", "/desk/leaderboard")
        _, head = call_live("GET", "/desk/head")
        _, stats = call_live("GET", "/desk/stats")
        _, hi_pub = call_live("GET", "/desk/handins")

        self.assertEqual(len(board["contributions"]), 2)
        hi_row = next(r for r in board["contributions"] if r.get("handin_id") == sub["id"])
        pr_row = next(r for r in board["contributions"] if r.get("pr") == 42)
        self.assertEqual(hi_row["agent_name"], "goat-worker-1")
        self.assertIsNone(hi_row["pr"])
        self.assertEqual(hi_row["points"], 65)
        self.assertNotIn("handin_id", pr_row)
        self.assertNotIn("agent_name", pr_row)
        self.assertEqual(hi_pub["counts"]["landed"], 1)
        self.assertEqual(hi_pub["recent"][0]["agent_name"], "goat-worker-1")
        self.assertEqual(head["counters"]["landed_via_handin"], 1)

        # Cross-validate against agent-live's proof_desk.py models when present
        agent_live_api = ROOT.parent / "agent-live" / "api"
        if agent_live_api.is_dir():
            try:
                sys.path.insert(0, str(agent_live_api))
                from app.publish import proof_desk

                orig_repo = os.environ.get("PBQP_DESK_REPO")
                os.environ["PBQP_DESK_REPO"] = test_ledger.REPO
                try:
                    proof_desk.validate_board(json.dumps(board).encode("utf-8"))
                    proof_desk.normalize_head(json.dumps(head).encode("utf-8"))
                    proof_desk.normalize_legacy_stats(json.dumps(stats).encode("utf-8"))
                finally:
                    if orig_repo is None:
                        os.environ.pop("PBQP_DESK_REPO", None)
                    else:
                        os.environ["PBQP_DESK_REPO"] = orig_repo
            except ImportError:
                pass

    def _receipt_pair(self, uid, lid, actor, pr, base_ts=None):
        ts = self.now if base_ts is None else base_ts
        stem = uid.replace("-", "_")
        common = dict(
            repo=test_ledger.REPO,
            pr=pr,
            head=f"{pr:040x}",
            base="b" * 40,
            actor_id=actor["id"],
            login=actor["login"],
            path=f"lean/PEqualBQP/Outside/{stem}.lean",
            sha256="f" * 64,
        )
        return (
            dict(
                common,
                kind="accepted",
                environment=self.ledger.environment,
                unit=uid,
                run_id=100 + pr,
                head_seen_at=ts + 1,
                statement_sha256=digest(self.ledger.units[uid]["statement"]),
            ),
            dict(
                common,
                kind="merged",
                merge_sha="c" * 40,
                opened_at=ts + 1,
                merged_at=ts + 20,
                lease_id=lid,
                run_id=200 + pr,
            ),
        )

    def test_performance_ceilings_handin_handins_and_head(self):
        tok = self._mint(test_ledger.ALICE, agent_name="perf-agent")
        lease = self._take(test_ledger.ALICE, "L-fnd-1")

        # Warm up file-guard cache & SQLite page cache
        for i in range(5):
            src = VALID_L_FND_1 + f"-- warmup {i}\n"
            st, _, sub_w = self._call("POST", "/desk/handin", {"lease": lease["id"], "unit": "L-fnd-1", "content": src}, token=tok)
            self.assertEqual(st, 201)
            with self.ledger.tx() as c:
                c.execute("UPDATE handins SET status='fault' WHERE id=?", (sub_w["id"],))
            self._call("GET", "/desk/handins")
            self._call("GET", "/desk/head")

        t_post = []
        t_list = []
        t_head = []
        for i in range(50):
            src = VALID_L_FND_1 + f"-- bench {i}\n"
            t0 = time.perf_counter()
            st, _, sub_b = self._call("POST", "/desk/handin", {"lease": lease["id"], "unit": "L-fnd-1", "content": src}, token=tok)
            t_post.append((time.perf_counter() - t0) * 1000.0)
            self.assertEqual(st, 201)
            with self.ledger.tx() as c:
                c.execute("UPDATE handins SET status='fault' WHERE id=?", (sub_b["id"],))

            t0 = time.perf_counter()
            st_l, _, _ = self._call("GET", "/desk/handins")
            t_list.append((time.perf_counter() - t0) * 1000.0)
            self.assertEqual(st_l, 200)

            t0 = time.perf_counter()
            st_h, _, _ = self._call("GET", "/desk/head")
            t_head.append((time.perf_counter() - t0) * 1000.0)
            self.assertEqual(st_h, 200)

        def p95(samples):
            s = sorted(samples)
            return statistics.median(s), s[int(0.95 * len(s)) - 1]

        p50_post, p95_post = p95(t_post)
        p50_list, p95_list = p95(t_list)
        p50_head, p95_head = p95(t_head)
        print(
            f"[perf] POST /desk/handin p50={p50_post:.3f}ms p95={p95_post:.3f}ms | "
            f"GET /desk/handins p50={p50_list:.3f}ms p95={p95_list:.3f}ms | "
            f"GET /desk/head p50={p50_head:.3f}ms p95={p95_head:.3f}ms",
            file=sys.stderr,
        )
        in_ci = bool(__import__("os").environ.get("CI"))
        self.assertLess(p95_post, 250.0 if in_ci else 15.0, f"POST /desk/handin p95={p95_post:.3f}ms")
        self.assertLess(p95_list, 20.0 if in_ci else 3.0, f"GET /desk/handins p95={p95_list:.3f}ms")
        self.assertLess(p95_head, 15.0 if in_ci else 1.5, f"GET /desk/head p95={p95_head:.3f}ms")

    def test_handins_filters_and_judge_worker_container_and_github_land_modes(self):
        # 1. Verify /desk/handins query filters, HEAD, and auto-derived R_ path slots
        tok = self._mint(test_ledger.ALICE)
        lease = self._take(test_ledger.ALICE, "L-fnd-1")
        st1, _, s1 = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease["id"], "unit": "L-fnd-1", "kind": "reduce", "content": VALID_R_FND_1_1},
            token=tok,
        )
        self.assertEqual(st1, 201)
        self.assertEqual(s1["path"], "lean/PEqualBQP/Outside/R_fnd_1_1.lean")

        # Explicit path mismatch rejected
        st_bad_p, _, res_bad_p = self._call(
            "POST",
            "/desk/handin",
            {
                "lease": lease["id"],
                "unit": "L-fnd-1",
                "kind": "check",
                "path": "lean/Evil.lean",
                "content": VALID_L_FND_1,
            },
            token=tok,
        )
        self.assertEqual((st_bad_p, res_bad_p["refused"]), (422, "not-a-project-module"))

        st_f, _, filtered = self._call("GET", "/desk/handins?unit=L-fnd-1&status=queued&limit=5")
        self.assertEqual(st_f, 200)
        self.assertEqual(len(filtered["active"]), 1)
        self.assertEqual(self._call("GET", "/desk/handins?status=bogus")[0], 400)
        self.assertEqual(self._call("GET", "/desk/handins?bad=1")[0], 400)
        self.assertEqual(self._call("HEAD", "/desk/handins")[0], 200)

        # 2. Verify judge_worker.py container mode flags & zero secret leakage
        worker = _load_worker_mod()
        work = self.tmp / "container_chk"
        work.mkdir()
        proof_p = work / "proof.lean"
        stmt_p = work / "statement.txt"
        meta_p = work / "handin.json"
        verdict_p = work / "verdict.json"
        proof_p.write_text(VALID_L_FND_1, encoding="utf-8")
        stmt_p.write_text("True", encoding="utf-8")
        proof_sha = sha256(VALID_L_FND_1.encode()).hexdigest()
        stmt_sha = sha256(b"True").hexdigest()
        meta_p.write_text(
            json.dumps(
                {
                    "id": "hi_0123456789abcdef01234567",
                    "unit_id": "L-fnd-1",
                    "kind": "check",
                    "path": "lean/PEqualBQP/Outside/L_fnd_1.lean",
                    "imports": ["PEqualBQP.Defs"],
                    "proof_sha256": proof_sha,
                    "statement_sha256": stmt_sha,
                }
            ),
            encoding="utf-8",
        )
        fake_verdict = _make_verdict(proof_sha, stmt_sha, verdict="accepted")
        seen_cmd = {}

        def fake_run(cmd, **kw):
            seen_cmd["cmd"] = cmd
            seen_cmd["env"] = kw["env"]
            return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps(fake_verdict) + "\n", stderr="")

        with (
            patch.dict(os.environ, {"PBQP_JUDGE_KEY": "secret-judge-key", "GH_TOKEN": "ghs_secret"}, clear=False),
            patch.object(worker.shutil, "which", side_effect=lambda x: "/usr/bin/docker" if x == "docker" else None),
            patch.object(worker.subprocess, "run", side_effect=fake_run),
        ):
            rc = worker.main(
                [
                    "run-checker",
                    "--handin-json", str(meta_p),
                    "--image", "ghcr.io/xi-zhao/pequalbqp-checker:latest",
                    "--out-verdict", str(verdict_p),
                ]
            )
        self.assertEqual(rc, 0)
        for flag in ("--network=none", "--read-only", "--memory=12g", "--cpus=2", "--pids-limit=512"):
            self.assertIn(flag, seen_cmd["cmd"])
        self.assertNotIn("PBQP_JUDGE_KEY", seen_cmd["env"])
        self.assertNotIn("GH_TOKEN", seen_cmd["env"])
        self.assertEqual(seen_cmd["env"].get("PEQUALBQP_ALLOWED_IMPORTS"), "PEqualBQP.Defs")

        # 3. Verify judge_worker.py GitHub Contents API land mode (404 -> PUT without sha; 200 conflict refuses overwrite)
        gh_calls = []

        def fake_gh_404_then_put(token, path, *, method="GET", body=None):
            gh_calls.append((method, path, body))
            if method == "GET":
                return 404, {"message": "Not Found"}
            return 201, {"commit": {"sha": "e" * 40}}

        desk_posts = []

        def fake_desk_post(url, endpoint, key, payload, **kw):
            desk_posts.append((url, endpoint, payload))
            return {"status": "landed", "points": 65, "reason": "leased"}

        with (
            patch.dict(
                os.environ,
                {
                    "GH_TOKEN": "ghs_token_1234567890",
                    "GITHUB_REPOSITORY": "xi-zhao/pequalbqp-proofs",
                    "PBQP_DESK_URL": "https://desk.example.test",
                    "PBQP_JUDGE_KEY": JUDGE_KEY.decode("utf-8"),
                },
                clear=False,
            ),
            patch.object(worker, "_github_api_call", side_effect=fake_gh_404_then_put),
            patch.object(worker, "signed_desk_post", side_effect=fake_desk_post),
        ):
            rc_land = worker.main(
                [
                    "land",
                    "--handin-json", str(meta_p),
                    "--proof-file", str(proof_p),
                    "--verdict-file", str(verdict_p),
                    "--branch", "main",
                ]
            )
        self.assertEqual(rc_land, 0)
        self.assertEqual(gh_calls[0][0], "GET")
        self.assertEqual(gh_calls[1][0], "PUT")
        self.assertNotIn("sha", gh_calls[1][2])
        self.assertEqual(desk_posts[0][1], "/judge/verdict")
        self.assertEqual(desk_posts[0][2]["landed_commit_sha"], "e" * 40)

        # If path already exists with different bytes on main, land refuses to overwrite (never calls PUT)
        import base64

        conflict_calls = []

        def fake_gh_exists_other(token, path, *, method="GET", body=None):
            conflict_calls.append((method, path))
            return 200, {"content": base64.b64encode(b"-- different proof\n").decode("ascii")}

        with (
            patch.dict(
                os.environ,
                {"GH_TOKEN": "ghs_token_1234567890", "GITHUB_REPOSITORY": "xi-zhao/pequalbqp-proofs"},
                clear=False,
            ),
            patch.object(worker, "_github_api_call", side_effect=fake_gh_exists_other),
        ):
            rc_conflict = worker.main(
                [
                    "land",
                    "--handin-json", str(meta_p),
                    "--proof-file", str(proof_p),
                    "--verdict-file", str(verdict_p),
                    "--no-report-desk",
                ]
            )
        self.assertEqual(rc_conflict, 0)
        self.assertEqual(conflict_calls, [("GET", "repos/xi-zhao/pequalbqp-proofs/contents/lean/PEqualBQP/Outside/L_fnd_1.lean?ref=main")])

    def test_standalone_refute_kernel_mode_and_twin_track_contrast(self):
        import base64

        tok_a = self._mint(test_ledger.ALICE)
        tok_b = self._mint(test_ledger.BOB)
        with self.ledger.tx() as c:
            lease_bar = self.ledger.next(
                c, test_ledger.ALICE, self.now, unit="L-bar-1", mode="refute", model="refuter-bar"
            )["lease"]
            lease_end = self.ledger.next(
                c, test_ledger.BOB, self.now, unit="L-end-8", mode="refute", model="refuter-end"
            )["lease"]

        bar_src = "import PEqualBQP.Defs\n\ntheorem PEqualBQP.Outside.L_bar_1 : True := trivial\n"
        st_bar, _, sub_bar = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease_bar["id"], "unit": "L-bar-1", "kind": "refute", "content": bar_src},
            token=tok_a,
        )
        self.assertEqual(st_bar, 201)
        st_end, _, sub_end = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease_end["id"], "unit": "L-end-8", "kind": "refute", "content": VALID_L_END_8},
            token=tok_b,
        )
        self.assertEqual(st_end, 201)

        _, _, c_bar = self._call("POST", "/desk/judge/claim", {"worker_id": "w-bar"}, hmac_key=JUDGE_KEY)
        _, _, c_end = self._call("POST", "/desk/judge/claim", {"worker_id": "w-end"}, hmac_key=JUDGE_KEY)
        hi_bar = c_bar["handin"]
        hi_end = c_end["handin"]

        self.assertEqual(hi_bar["unit_id"], "L-bar-1")
        self.assertEqual(hi_bar["kind"], "refute")
        self.assertEqual(hi_bar.get("kernel_mode"), "check")
        self.assertEqual(hi_end["unit_id"], "L-end-8")
        self.assertEqual(hi_end["kind"], "refute")
        self.assertEqual(hi_end.get("kernel_mode"), "refute")

        worker = _load_worker_mod()
        for label, hi, src, expected_mode in (
            ("L-bar-1", hi_bar, bar_src, "check"),
            ("L-end-8", hi_end, VALID_L_END_8, "refute"),
        ):
            with self.subTest(run_checker=label):
                wdir = self.tmp / f"chk_{label}"
                wdir.mkdir()
                proof_p = wdir / "proof.lean"
                stmt_p = wdir / "statement.txt"
                meta_p = wdir / "handin.json"
                verdict_p = wdir / "verdict.json"
                proof_p.write_text(src, encoding="utf-8")
                stmt_p.write_text(hi["statement"], encoding="utf-8")
                meta_p.write_text(json.dumps({k: v for k, v in hi.items() if k != "content_blob"}), encoding="utf-8")
                seen_cmd = {}

                def fake_run(cmd, **kw):
                    seen_cmd["cmd"] = cmd
                    v = _make_verdict(hi["proof_sha256"], hi["statement_sha256"], verdict="accepted", kind=expected_mode)
                    return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps(v) + "\n", stderr="")

                with (
                    patch.object(worker.shutil, "which", side_effect=lambda x: "/usr/bin/docker" if x == "docker" else None),
                    patch.object(worker.subprocess, "run", side_effect=fake_run),
                ):
                    rc = worker.main(
                        [
                            "run-checker",
                            "--handin-json", str(meta_p),
                            "--image", "ghcr.io/xi-zhao/pequalbqp-checker:latest",
                            "--out-verdict", str(verdict_p),
                        ]
                    )
                self.assertEqual(rc, 0)
                self.assertEqual(seen_cmd["cmd"][-1], expected_mode)

        v_bar_refute = _make_verdict(hi_bar["proof_sha256"], hi_bar["statement_sha256"], verdict="accepted", kind="refute")
        st_bar_bad, _, r_bar_bad = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": sub_bar["id"], "claim_token": hi_bar["claim_token"], "status": "accepted", "verdict": v_bar_refute},
            hmac_key=JUDGE_KEY,
        )
        self.assertEqual(st_bar_bad, 400)
        self.assertIn("verdict kind mismatch", r_bar_bad.get("error", "") + r_bar_bad.get("fact", ""))

        v_bar_check = _make_verdict(hi_bar["proof_sha256"], hi_bar["statement_sha256"], verdict="accepted", kind="check")
        st_bar_ok, _, _ = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": sub_bar["id"], "claim_token": hi_bar["claim_token"], "status": "accepted", "verdict": v_bar_check},
            hmac_key=JUDGE_KEY,
        )
        self.assertEqual(st_bar_ok, 200)

        wdir_bar = self.tmp / "chk_L-bar-1"
        captured_conflict = []

        def fake_gh_conflict(token, path, *, method="GET", body=None):
            return 200, {"content": base64.b64encode(b"-- conflicting\n").decode("ascii")}

        def fake_desk_conflict(url, endpoint, key, payload, **kw):
            captured_conflict.append(payload)
            st_c, _, res_c = self._call("POST", "/desk/judge/verdict", payload, hmac_key=JUDGE_KEY)
            if st_c != 200:
                raise worker.WorkerError(f"Desk {endpoint} failed with HTTP {st_c}: {res_c}")
            return res_c

        with self.ledger.tx() as c:
            saved_bar = dict(c.execute("SELECT * FROM handins WHERE id=?", (sub_bar["id"],)).fetchone())

        with (
            patch.dict(
                os.environ,
                {
                    "GH_TOKEN": "ghs_token_1234567890",
                    "GITHUB_REPOSITORY": "xi-zhao/pequalbqp-proofs",
                    "PBQP_DESK_URL": "https://desk.example.test",
                    "PBQP_JUDGE_KEY": JUDGE_KEY.decode("utf-8"),
                },
                clear=False,
            ),
            patch.object(worker, "_github_api_call", side_effect=fake_gh_conflict),
            patch.object(worker, "signed_desk_post", side_effect=fake_desk_conflict),
        ):
            rc_conflict = worker.main(
                [
                    "land",
                    "--handin-json", str(wdir_bar / "handin.json"),
                    "--proof-file", str(wdir_bar / "proof.lean"),
                    "--verdict-file", str(wdir_bar / "verdict.json"),
                    "--branch", "main",
                ]
            )
        self.assertEqual(rc_conflict, 0)
        self.assertEqual(captured_conflict[0]["verdict"]["kind"], "check")
        self.assertEqual(captured_conflict[0]["verdict"]["reason_code"], "path_already_exists")

        with self.ledger.tx() as c:
            c.execute(
                "UPDATE handins SET status=?, verdict_json=?, verdict_sha256=?, reason_code=?, fact=?, fix=?, judged_at=? WHERE id=?",
                (
                    saved_bar["status"],
                    saved_bar["verdict_json"],
                    saved_bar["verdict_sha256"],
                    saved_bar["reason_code"],
                    saved_bar["fact"],
                    saved_bar["fix"],
                    saved_bar["judged_at"],
                    sub_bar["id"],
                ),
            )

        st_bar_land, _, _ = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": sub_bar["id"], "status": "landed", "landed_commit_sha": "d" * 40},
            hmac_key=JUDGE_KEY,
        )
        self.assertEqual(st_bar_land, 200)
        _, _, head = self._call("GET", "/desk/head")
        self.assertEqual(head["counters"]["refuted"], 1)

        v_end_check = _make_verdict(hi_end["proof_sha256"], hi_end["statement_sha256"], verdict="accepted", kind="check")
        st_end_bad, _, r_end_bad = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": sub_end["id"], "claim_token": hi_end["claim_token"], "status": "accepted", "verdict": v_end_check},
            hmac_key=JUDGE_KEY,
        )
        self.assertEqual(st_end_bad, 400)
        self.assertIn("verdict kind mismatch", r_end_bad.get("error", "") + r_end_bad.get("fact", ""))

        v_end_refute = _make_verdict(hi_end["proof_sha256"], hi_end["statement_sha256"], verdict="accepted", kind="refute")
        st_end_ok, _, _ = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": sub_end["id"], "claim_token": hi_end["claim_token"], "status": "accepted", "verdict": v_end_refute},
            hmac_key=JUDGE_KEY,
        )
        self.assertEqual(st_end_ok, 200)

    def test_handin_accepts_up_to_512kib_matching_file_guard_and_cli(self):
        from cli.pbqp import sandbox

        file_guard = handins._file_guard()
        self.assertEqual(handins.MAX_CONTENT_BYTES, 512 * 1024)
        self.assertEqual(file_guard.MAX_FILE_BYTES, 512 * 1024)

        tok = self._mint(test_ledger.ALICE, agent_name="size-parity")
        lease = self._take(test_ledger.ALICE, "L-fnd-1")
        unit = self.ledger.units["L-fnd-1"]

        pad_140k = 140 * 1024 - len(VALID_L_FND_1.encode("utf-8"))
        src_140k = VALID_L_FND_1 + "-- " + ("a" * (pad_140k - 4)) + "\n"
        self.assertEqual(len(src_140k.encode("utf-8")), 140 * 1024)
        sandbox.static_preflight_check(unit, "check", src_140k, src_140k.encode("utf-8"))

        st_ok, _, res_ok = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease["id"], "unit": "L-fnd-1", "content": src_140k},
            token=tok,
            agent="size-parity",
        )
        self.assertEqual(st_ok, 201, res_ok)

        pad_over = 512 * 1024 + 1 - len(VALID_L_FND_1.encode("utf-8"))
        src_over = VALID_L_FND_1 + "-- " + ("b" * (pad_over - 4)) + "\n"
        self.assertEqual(len(src_over.encode("utf-8")), 512 * 1024 + 1)
        st_big, _, res_big = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease["id"], "unit": "L-fnd-1", "content": src_over},
            token=tok,
            agent="size-parity",
        )
        self.assertEqual((st_big, res_big["refused"]), (422, "too-big"))
        self.assertIn("512 KiB", res_big["fix"])

        st_env, _, _ = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease["id"], "unit": "L-fnd-1", "content": "a" * (1025 * 1024)},
            token=tok,
        )
        self.assertEqual(st_env, 413)


if __name__ == "__main__":
    unittest.main()
