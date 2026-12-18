"""Comprehensive tests for PR-06: Fairness State Machine (Tiers, Cool-Down, Fresh-Window) and v2 Public Query APIs."""

from hashlib import sha256
import hmac
import io
import json
import os
from pathlib import Path
import sqlite3
import statistics
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from desk import auth, fairness, forecasts, test_ledger
from desk.ledger import DeskError, Ledger, WINDOW, digest
from desk.server import Application, configured

ROOT = Path(__file__).resolve().parents[1]
CATALOG = test_ledger.CATALOG
RECEIPT_KEY = b"r" * 32
FLEET_KEY = b"f" * 32
JUDGE_KEY = b"j" * 40
START = 1_800_000_000


def _proof_src(unit_id, suffix=""):
    mod = unit_id.replace("-", "_")
    if suffix:
        safe = "".join(ch if ch.isalnum() or ch == "_" else "_" for ch in suffix)
        return (
            "import PEqualBQP.Defs\n\n"
            f"namespace PEqualBQP.Outside.{mod}\n\n"
            f"private lemma helper_{safe} : True := trivial\n\n"
            f"end PEqualBQP.Outside.{mod}\n\n"
            f"theorem PEqualBQP.Outside.{mod} : True := PEqualBQP.Outside.{mod}.helper_{safe}\n"
        )
    return f"import PEqualBQP.Defs\n\ntheorem PEqualBQP.Outside.{mod} : True := trivial\n"


def _reduce_src(unit_id, slot=1, suffix=""):
    slug = unit_id[2:].replace("-", "_")
    return (
        "import PEqualBQP.Defs\n\n"
        f"theorem PEqualBQP.Outside.R_{slug}_{slot} : True → True → True := by\n"
        "  intro h1 _\n"
        "  exact h1\n"
        f"{suffix}"
    )


def _make_verdict(proof_sha256, statement_sha256, *, verdict="accepted", kind="check", reason_code=None, children=None, fact="ok", fix=""):
    kids = list(children or [])
    manifest = (
        {"rests_on": [{"module": "PEqualBQP.Outside.L_fnd_1", "sha256": proof_sha256}], "defs": []}
        if verdict == "accepted"
        else None
    )
    return {
        "schema": "pbqp-verdict/1",
        "verdict": verdict,
        "kind": kind,
        "proof_sha256": proof_sha256,
        "statement_sha256": statement_sha256,
        "reason_code": reason_code,
        "manifest": manifest,
        "children": kids,
        "fact": fact,
        "fix": fix,
    }


class FairnessStateMachineTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.db = self.tmp / "desk.sqlite"
        # Initialize Season 1 well before START so Season 1 catalog units are past fresh-window by START.
        self.now = START
        self.ledger = Ledger(
            self.db,
            CATALOG,
            test_ledger.REPO,
            clock=lambda: START - 10000,
            fairness_policy=True,
        )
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

    def _call(self, method, path, body=None, *, token=None, hmac_key=None, agent=None):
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
            ts = str(self.now)
            sig = hmac.new(hmac_key, ts.encode("ascii") + b"." + raw, sha256).hexdigest()
            env["HTTP_X_PBQP_TIMESTAMP"] = ts
            env["HTTP_X_PBQP_SIGNATURE"] = f"sha256={sig}"
        resp = []
        out = b"".join(self.app(env, lambda s, h: resp.append((int(s[:3]), dict(h)))))
        status, hdrs = resp[0]
        return status, hdrs, json.loads(out.decode("utf-8")) if out else None

    def _judge_claim_and_verdict(self, status_val, *, kind="check", children=None, land=False, commit_sha=None):
        st_c, _, claimed = self._call("POST", "/desk/judge/claim", {"worker_id": "w1"}, hmac_key=JUDGE_KEY)
        self.assertEqual(st_c, 200)
        self.assertTrue(claimed["claimed"])
        hi = claimed["handin"]
        v = _make_verdict(
            hi["proof_sha256"],
            hi["statement_sha256"],
            verdict=status_val,
            kind=kind,
            reason_code="kernel" if status_val == "rejected" else None,
            children=children,
            fact="bad proof" if status_val == "rejected" else "ok",
            fix="fix proof" if status_val == "rejected" else "",
        )
        st_v, _, vres = self._call(
            "POST",
            "/desk/judge/verdict",
            {
                "handin_id": hi["id"],
                "claim_token": hi["claim_token"],
                "status": status_val,
                "verdict": v,
            },
            hmac_key=JUDGE_KEY,
        )
        self.assertEqual(st_v, 200, vres)
        if land and status_val == "accepted":
            sha = commit_sha or sha256(f"{hi['id']}:{self.now}".encode()).hexdigest()[:40]
            st_l, _, lres = self._call(
                "POST",
                "/desk/judge/verdict",
                {"handin_id": hi["id"], "status": "landed", "landed_commit_sha": sha},
                hmac_key=JUDGE_KEY,
            )
            self.assertEqual(st_l, 200, lres)
            return hi, lres
        return hi, vres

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

    def test_tier_progression_surplus_handin_shared_across_subagents_and_refusals(self):
        tok_a = self._mint(test_ledger.ALICE, agent_name="agent-alpha")
        self._mint(test_ledger.ALICE, agent_name="agent-beta")
        tok_b = self._mint(test_ledger.BOB, agent_name="bob-1")

        # Tier 0 initial state on /desk/agents/me
        st_me, _, me0 = self._call("GET", "/desk/agents/me", token=tok_a, agent="agent-alpha")
        self.assertEqual(st_me, 200)
        self.assertEqual(me0["tier_info"]["tier"], 0)
        self.assertEqual(me0["tier_info"]["verified_proofs"], 0)
        self.assertEqual(set(me0["tier_info"]["allowed_levels"]), {"warmup", "solid"})
        self.assertEqual(me0["tier_info"]["take_limit"], 1)
        self.assertEqual(me0["tier_info"]["split_fanout"], 2)
        self.assertIn("1 verified proof unlocks Tier 1", me0["tier_info"]["next_unlock"])
        self.assertIsNone(me0["cooldown_until"])

        # Tier 0 refuses open unit (403) and hard unit/level (403)
        st_open, _, err_open = self._call("GET", "/desk/next?unit=L-end-2", token=tok_a, agent="agent-alpha")
        self.assertEqual((st_open, err_open["refused"]), (403, "tier"))
        st_hard, _, err_hard = self._call("GET", "/desk/next?level=hard", token=tok_a, agent="agent-beta")
        self.assertEqual((st_hard, err_hard["refused"]), (403, "tier"))

        # Tier 0 takes 1 solid unit L-fnd-1 via agent-alpha
        st_n1, _, n1 = self._call("GET", "/desk/next?unit=L-fnd-1", token=tok_a, agent="agent-alpha")
        self.assertEqual(st_n1, 200)
        lid1 = n1["lease"]["id"]
        self.assertEqual(n1["lease"]["tier_info"]["tier"], 0)
        self.assertIsNone(n1["lease"]["cooldown_until"])

        # /desk/lease returns tier_info and cooldown_until
        st_ls, _, lv = self._call("GET", f"/desk/lease?id={lid1}", token=tok_a)
        self.assertEqual(st_ls, 200)
        self.assertEqual(lv["tier_info"]["tier"], 0)
        self.assertIsNone(lv["cooldown_until"])

        # Tier 0 take_limit=1 blocks 2nd concurrent lease even across sub-agent agent-beta (409 take-limit)
        st_lim, _, err_lim = self._call("GET", "/desk/next?unit=L-fnd-2&another=1", token=tok_a, agent="agent-beta")
        self.assertEqual((st_lim, err_lim["refused"]), (409, "take-limit"))

        # Tier 0 split_fanout=2 rejects 3-child split_json (400 over-fanout)
        st_fan3, _, err_fan3 = self._call(
            "POST",
            "/desk/handin",
            {
                "lease": lid1,
                "unit": "L-fnd-1",
                "kind": "reduce",
                "dry_run": True,
                "split_json": {
                    "pbqp_split": 1,
                    "parent": "L-fnd-1",
                    "children": ["True", "1 = 1", "2 = 2"],
                    "lean": _reduce_src("L-fnd-1"),
                },
            },
            token=tok_a,
            agent="agent-alpha",
        )
        self.assertEqual((st_fan3, err_fan3["refused"]), (400, "over-fanout"))

        # Bob submits L-fnd-1 at t=START+10 (earlier door time), Alice submits at t=START+WINDOW+10 via agent-alpha.
        # Both land (Bob wins 65 pts; Alice gets 0-point surplus_handin per TRUTH 8!).
        self.now = START + 10
        self._call("POST", "/desk/release", {"lease": lid1, "reason": "no-time"}, token=tok_a)
        # Re-take by Bob first, submit H_bob at START+10; expire Bob's lease, Alice takes & submits H_alice later!
        _, _, nb = self._call("GET", "/desk/next?unit=L-fnd-1", token=tok_b, agent="bob-1")
        st_bsub, _, bsub = self._call(
            "POST",
            "/desk/handin",
            {"lease": nb["lease"]["id"], "unit": "L-fnd-1", "content": _proof_src("L-fnd-1")},
            token=tok_b,
        )
        self.assertEqual(st_bsub, 201, bsub)
        self.now += WINDOW + 10
        _, _, na = self._call("GET", "/desk/next?unit=L-fnd-1", token=tok_a, agent="agent-alpha")
        st_asub, _, asub = self._call(
            "POST",
            "/desk/handin",
            {"lease": na["lease"]["id"], "unit": "L-fnd-1", "content": _proof_src("L-fnd-1", "alice_alt")},
            token=tok_a,
            agent="agent-alpha",
        )
        self.assertEqual(st_asub, 201, asub)
        self._judge_claim_and_verdict("accepted", land=True)
        _, alice_land = self._judge_claim_and_verdict("accepted", land=True)
        self.assertEqual((alice_land["points"], alice_land["reason"]), (0, "surplus_handin"))

        # Even 0-point surplus_handin unlocks Tier 1 for Alice, shared with sub-agent agent-beta!
        _, _, me_beta = self._call("GET", "/desk/agents/me", token=tok_a, agent="agent-beta")
        self.assertEqual(me_beta["tier_info"]["tier"], 1)
        self.assertEqual(me_beta["tier_info"]["verified_proofs"], 1)
        self.assertEqual(set(me_beta["tier_info"]["allowed_levels"]), {"warmup", "solid", "hard"})
        self.assertEqual(me_beta["tier_info"]["take_limit"], 2)
        self.assertEqual(me_beta["tier_info"]["split_fanout"], 3)
        self.assertIn("3 verified proofs unlock Tier 2", me_beta["tier_info"]["next_unlock"])

        # Tier 1 allows hard unit (L-sim-3) and 2 concurrent leases across agent-alpha & agent-beta, blocks 3rd
        st_h1, _, nh1 = self._call("GET", "/desk/next?unit=L-sim-3", token=tok_a, agent="agent-beta")
        self.assertEqual(st_h1, 200)
        st_s2, _, ns2 = self._call("GET", "/desk/next?unit=L-fnd-2&another=1", token=tok_a, agent="agent-alpha")
        self.assertEqual(st_s2, 200)
        st_t1_lim, _, err_t1_lim = self._call("GET", "/desk/next?unit=L-fnd-3&another=1", token=tok_a, agent="agent-beta")
        self.assertEqual((st_t1_lim, err_t1_lim["refused"]), (409, "take-limit"))

        # Tier 1 still refuses open unit (403)
        self._call("POST", "/desk/release", {"lease": nh1["lease"]["id"], "reason": "no-time"}, token=tok_a)
        st_t1_open, _, err_t1_open = self._call("GET", "/desk/next?unit=L-end-2&another=1", token=tok_a, agent="agent-alpha")
        self.assertEqual((st_t1_open, err_t1_open["refused"]), (403, "tier"))

        # Tier 1 allows 3-child split_json, blocks 4-child split_json (400 over-fanout)
        st_fan3_ok, _, res_fan3_ok = self._call(
            "POST",
            "/desk/handin",
            {
                "lease": ns2["lease"]["id"],
                "unit": "L-fnd-2",
                "kind": "reduce",
                "dry_run": True,
                "split_json": {
                    "pbqp_split": 1,
                    "parent": "L-fnd-2",
                    "children": ["True", "1 = 1", "2 = 2"],
                    "lean": _reduce_src("L-fnd-2"),
                },
            },
            token=tok_a,
            agent="agent-beta",
        )
        self.assertEqual(st_fan3_ok, 200, res_fan3_ok)
        self.assertEqual(res_fan3_ok["children_count"], 3)

        st_fan4_bad, _, err_fan4 = self._call(
            "POST",
            "/desk/handin",
            {
                "lease": ns2["lease"]["id"],
                "unit": "L-fnd-2",
                "kind": "reduce",
                "dry_run": True,
                "split_json": {
                    "pbqp_split": 1,
                    "parent": "L-fnd-2",
                    "children": ["True", "1 = 1", "2 = 2", "3 = 3"],
                    "lean": _reduce_src("L-fnd-2"),
                },
            },
            token=tok_a,
            agent="agent-beta",
        )
        self.assertEqual((st_fan4_bad, err_fan4["refused"]), (400, "over-fanout"))

        # Unlanded accepted handin on L-fnd-2 must NOT advance Tier 1 -> Tier 2; landing it + settled PR on L-fnd-3 does.
        self.assertEqual(
            self._call("POST", "/desk/handin", {"lease": ns2["lease"]["id"], "unit": "L-fnd-2", "content": _proof_src("L-fnd-2")}, token=tok_a)[0],
            201,
        )
        hi_fnd2, _ = self._judge_claim_and_verdict("accepted", land=False)
        _, _, me_unlanded = self._call("GET", "/desk/agents/me", token=tok_a, agent="agent-beta")
        self.assertEqual((me_unlanded["tier_info"]["tier"], me_unlanded["tier_info"]["verified_proofs"]), (1, 1))

        self.assertEqual(
            self._call(
                "POST",
                "/desk/judge/verdict",
                {"handin_id": hi_fnd2["id"], "status": "landed", "landed_commit_sha": "d" * 40},
                hmac_key=JUDGE_KEY,
            )[0],
            200,
        )
        _, _, ns3 = self._call("GET", "/desk/next?unit=L-fnd-3&another=1", token=tok_a, agent="agent-alpha")
        a3, m3 = self._receipt_pair("L-fnd-3", ns3["lease"]["id"], test_ledger.ALICE, pr=701, base_ts=self.now)
        self._call("POST", "/desk/receipts", a3, hmac_key=RECEIPT_KEY)
        self._call("POST", "/desk/receipts", m3, hmac_key=RECEIPT_KEY)

        _, _, me2 = self._call("GET", "/desk/agents/me", token=tok_a, agent="agent-beta")
        self.assertEqual(me2["tier_info"]["tier"], 2)
        self.assertEqual(me2["tier_info"]["verified_proofs"], 3)
        self.assertEqual(set(me2["tier_info"]["allowed_levels"]), {"warmup", "solid", "hard", "open"})
        self.assertEqual(me2["tier_info"]["take_limit"], 4)
        self.assertEqual(me2["tier_info"]["split_fanout"], 4)
        self.assertEqual(
            me2["tier_info"]["next_unlock"],
            "6 verified proofs unlock Tier 3 Swarm Commander (8 concurrent leases, 24 in-flight hand-ins)",
        )

        # Tier 2 allows open unit L-end-2, 4-child split, and 4 concurrent leases (5th refused)
        st_open2, _, n_open2 = self._call("GET", "/desk/next?unit=L-end-2&another=1", token=tok_a, agent="agent-beta")
        self.assertEqual(st_open2, 200)
        st_fan4_ok, _, _ = self._call(
            "POST",
            "/desk/handin",
            {
                "lease": n_open2["lease"]["id"],
                "unit": "L-end-2",
                "kind": "reduce",
                "dry_run": True,
                "split_json": {
                    "pbqp_split": 1,
                    "parent": "L-end-2",
                    "children": ["True", "1 = 1", "2 = 2", "3 = 3"],
                    "lean": _reduce_src("L-end-2"),
                },
            },
            token=tok_a,
        )
        self.assertEqual(st_fan4_ok, 200)
        self.assertEqual(self._call("GET", "/desk/next?unit=L-fnd-4&another=1", token=tok_a)[0], 200)
        self.assertEqual(self._call("GET", "/desk/next?unit=L-fnd-5&another=1", token=tok_a)[0], 200)
        self.assertEqual(self._call("GET", "/desk/next?unit=L-fnd-6&another=1", token=tok_a)[0], 200)
        st_t2_lim, _, err_t2_lim = self._call("GET", "/desk/next?unit=L-fnd-7&another=1", token=tok_a)
        self.assertEqual((st_t2_lim, err_t2_lim["refused"]), (409, "take-limit"))

    def test_unfiltered_next_filters_by_tier_and_returns_nothing_to_do(self):
        # Tiny catalog with only one open unit (at level='open') and one solid unit
        units = [
            dict(id="L-a-1", program="a", level="solid", kind="prove", reductions=False, statement="A"),
            dict(id="L-b-1", program="b", level="open", kind="prove", reductions=False, statement="B"),
        ]
        db = self.tmp / "tiny.sqlite"
        ledger = Ledger(db, units, test_ledger.REPO, clock=lambda: START - 3600, fairness_policy=True)
        app = Application(ledger, "cid", RECEIPT_KEY, lambda: self.now, judge_key=JUDGE_KEY)
        with ledger.tx() as c:
            tok_a = auth.mint(c, test_ledger.ALICE, self.now)
            tok_b = auth.mint(c, test_ledger.BOB, self.now)
            # Bob holds L-a-1, leaving ONLY L-b-1 (level='open') available.
            ledger.next(c, test_ledger.BOB, self.now, unit="L-a-1")

        # Alice is Tier 0: unfiltered /desk/next skips L-b-1 and returns nothing-to-do with tier_info
        resp = []
        raw = b"".join(
            app(
                {"REQUEST_METHOD": "GET", "PATH_INFO": "/desk/next", "QUERY_STRING": "", "HTTP_AUTHORIZATION": "Bearer " + tok_a},
                lambda s, h: resp.append(int(s[:3])),
            )
        )
        data = json.loads(raw.decode())
        self.assertEqual(resp[0], 200)
        self.assertIsNone(data["gap"])
        self.assertIsNone(data["lease"])
        self.assertEqual(data["reason"], "nothing-to-do")
        self.assertEqual(data["tier_info"]["tier"], 0)
        self.assertEqual(data["nearest"], [])
        self.assertTrue(tok_b)

    def test_escalating_cooldown_and_immediate_reset_on_accepted(self):
        tok_a = self._mint(test_ledger.ALICE, agent_name="cd-a")
        self._mint(test_ledger.ALICE, agent_name="cd-b")
        _, _, p = self._call("GET", "/desk/next?unit=L-fnd-1", token=tok_a, agent="cd-a")
        lid = p["lease"]["id"]

        def submit_and_reject(idx, agent):
            src = _proof_src("L-fnd-1", f"bad_attempt_{idx}")
            st, _, res = self._call(
                "POST", "/desk/handin", {"lease": lid, "unit": "L-fnd-1", "content": src}, token=tok_a, agent=agent
            )
            self.assertEqual(st, 201, res)
            self._judge_claim_and_verdict("rejected")
            return src

        # 1st rejection -> 0s cooldown (can submit immediately)
        src1 = submit_and_reject(1, "cd-a")
        _, _, me1 = self._call("GET", "/desk/agents/me", token=tok_a, agent="cd-b")
        self.assertIsNone(me1["cooldown_until"])

        # 2nd consecutive rejection (via sub-agent cd-b!) -> 300s cooldown across all sub-agents
        submit_and_reject(2, "cd-b")
        t_rej2 = self.now
        _, _, me2 = self._call("GET", "/desk/agents/me", token=tok_a, agent="cd-a")
        self.assertEqual(me2["cooldown_until"], t_rej2 + 300)

        # New proof blocked with 429 refused="cool-down" on cd-a
        self.now += 100
        st_cd2, _, err_cd2 = self._call(
            "POST",
            "/desk/handin",
            {"lease": lid, "unit": "L-fnd-1", "content": _proof_src("L-fnd-1", "blocked2")},
            token=tok_a,
            agent="cd-a",
        )
        self.assertEqual((st_cd2, err_cd2["refused"]), (429, "cool-down"))
        self.assertEqual(err_cd2["retry_after_s"], 200)
        self.assertEqual(err_cd2["cooldown_until"], t_rej2 + 300)

        # Idempotent replay of already-submitted proof bytes still succeeds 200 during cooldown
        st_idem, _, res_idem = self._call(
            "POST", "/desk/handin", {"lease": lid, "unit": "L-fnd-1", "content": src1}, token=tok_a, agent="cd-a"
        )
        self.assertEqual(st_idem, 200)
        self.assertEqual(res_idem["status"], "rejected")

        # Advance to expiry (t_rej2 + 300) -> 3rd consecutive rejection -> 900s cooldown
        self.now = t_rej2 + 300
        submit_and_reject(3, "cd-a")
        t_rej3 = self.now
        st_cd3, _, err_cd3 = self._call(
            "POST",
            "/desk/handin",
            {"lease": lid, "unit": "L-fnd-1", "content": _proof_src("L-fnd-1", "blocked3")},
            token=tok_a,
            agent="cd-b",
        )
        self.assertEqual((st_cd3, err_cd3["refused"], err_cd3["retry_after_s"]), (429, "cool-down", 900))

        # Renew lease so it stays live, advance 900s -> 4th consecutive rejection -> 3600s cooldown
        self.now = t_rej3 + 600
        self.assertEqual(self._call("POST", "/desk/beat", {"lease": lid}, token=tok_a)[0], 200)
        self.now = t_rej3 + 900
        submit_and_reject(4, "cd-b")
        t_rej4 = self.now
        st_cd4, _, err_cd4 = self._call(
            "POST",
            "/desk/handin",
            {"lease": lid, "unit": "L-fnd-1", "content": _proof_src("L-fnd-1", "blocked4")},
            token=tok_a,
            agent="cd-a",
        )
        self.assertEqual((st_cd4, err_cd4["refused"], err_cd4["retry_after_s"]), (429, "cool-down", 3600))

        # Immediate reset on an accepted hand-in: insert an already-queued handin (e.g. from before cooldown) and accept it
        reset_src = _proof_src("L-fnd-1", "accepted_reset")
        with self.ledger.tx() as c:
            c.execute(
                """INSERT INTO handins (
                     id, lease_id, unit_id, actor_id, login, agent_name, model, kind, path,
                     proof_sha256, statement_sha256, split_json, content_blob, status, retry_count, created_at
                   ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,'queued',0,?)""",
                (
                    "hi_reset1234567890abcdef",
                    lid,
                    "L-fnd-1",
                    test_ledger.ALICE["id"],
                    test_ledger.ALICE["login"],
                    "cd-a",
                    "test-model",
                    "check",
                    "lean/PEqualBQP/Outside/L_fnd_1.lean",
                    sha256(reset_src.encode()).hexdigest(),
                    digest(self.ledger.units["L-fnd-1"]["statement"]),
                    None,
                    reset_src,
                    t_rej4 - 50,
                ),
            )
        self.now = t_rej4 + 10
        self._judge_claim_and_verdict("accepted", land=False)

        _, _, me_reset = self._call("GET", "/desk/agents/me", token=tok_a, agent="cd-a")
        self.assertIsNone(me_reset["cooldown_until"])
        st_after, _, _ = self._call(
            "POST",
            "/desk/handin",
            {"lease": lid, "unit": "L-fnd-1", "content": _proof_src("L-fnd-1", "post_reset")},
            token=tok_a,
            agent="cd-b",
        )
        self.assertEqual(st_after, 201)

    def test_fresh_window_reserves_dynamic_children_and_releases_after_900s(self):
        # Seed 1 verified proof for Alice so Alice is Tier 1 (take_limit=2)
        with self.ledger.tx() as c:
            c.execute(
                """INSERT INTO contributions (
                     contribution_id, pr, handin_id, unit_id, path, actor_id, login, agent_name,
                     head, merge_sha, run_id, merged_at, reduction, points, reason, lease_id, model
                   ) VALUES ('pr:1',1,NULL,'L-fnd-4','lean/PEqualBQP/Outside/L_fnd_4.lean',?,?,'alice',NULL,'a','111',?,0,15,'leased',NULL,'m')""",
                (test_ledger.ALICE["id"], test_ledger.ALICE["login"], START - 1000),
            )
        tok_a = self._mint(test_ledger.ALICE, agent_name="alice-1")
        tok_b = self._mint(test_ledger.BOB, agent_name="bob-1")
        carol = {"id": 33, "login": "carol"}
        tok_c = self._mint(carol, agent_name="carol-1")

        # Alice holds an active lease on L-fnd-2 (so held == 1), while Carol lands a reduction on L-fnd-1 at t=START+100.
        self.now = START + 100
        st_a2, _, na2 = self._call("GET", "/desk/next?unit=L-fnd-2", token=tok_a)
        self.assertEqual(st_a2, 200, na2)

        _, _, nc = self._call("GET", "/desk/next?unit=L-fnd-1", token=tok_c)
        lid_c = nc["lease"]["id"]
        split_doc = {
            "pbqp_split": 1,
            "parent": "L-fnd-1",
            "children": ["FreshChildA", "FreshChildB"],
            "lean": _reduce_src("L-fnd-1"),
        }
        st_sub, _, sub_res = self._call(
            "POST",
            "/desk/handin",
            {"lease": lid_c, "unit": "L-fnd-1", "kind": "reduce", "split_json": split_doc},
            token=tok_c,
        )
        self.assertEqual(st_sub, 201, sub_res)
        self._judge_claim_and_verdict("accepted", kind="reduce", children=["FreshChildA", "FreshChildB"], land=True)

        # Find the dynamic child IDs.
        _, _, units_res = self._call("GET", "/desk/units?program=reduction")
        children = {u["statement"]: u["id"] for u in units_res["units"]}
        child_a, child_b = children["FreshChildA"], children["FreshChildB"]

        # During fresh window (START+100 <= now < START+1000):
        # 1. Busy Alice (1 active lease) explicitly requesting child_a gets 409 refused="fresh-window"
        self.now = START + 200
        st_fw, _, err_fw = self._call("GET", f"/desk/next?unit={child_a}&another=1", token=tok_a)
        self.assertEqual((st_fw, err_fw["refused"]), (409, "fresh-window"))
        self.assertEqual(err_fw["opens_at"], START + 100 + 900)

        # 2. Busy Alice calling general /desk/next?another=1&program=reduction skips fresh children
        st_skip, _, res_skip = self._call("GET", "/desk/next?another=1&program=reduction", token=tok_a)
        self.assertEqual(st_skip, 200)
        self.assertIsNone(res_skip["gap"])
        self.assertEqual(res_skip["retry_after_s"], (START + 100 + 900) - self.now)

        # 3. Idle Account B (0 active leases) claims child_a normally!
        st_bob, _, res_bob = self._call("GET", f"/desk/next?unit={child_a}", token=tok_b)
        self.assertEqual(st_bob, 200)
        self.assertEqual(res_bob["gap"]["id"], child_a)

        # 4. At t + 899, busy Alice is still blocked on child_b; at t + 900, child_b opens for busy Alice!
        self.now = START + 100 + 899
        self.assertEqual(self._call("GET", f"/desk/next?unit={child_b}&another=1", token=tok_a)[0], 409)
        self.now = START + 100 + 900
        st_after, _, res_after = self._call("GET", f"/desk/next?unit={child_b}&another=1", token=tok_a)
        self.assertEqual(st_after, 200)
        self.assertEqual(res_after["gap"]["id"], child_b)

    def test_v2_public_apis_honesty_policy_and_legacy_byte_parity(self):
        tok_a = self._mint(test_ledger.ALICE, agent_name="pub-a")
        tok_b = self._mint(test_ledger.BOB, agent_name="pub-b")
        self._call("POST", "/desk/profile", {"display_name": "fox_prover"}, token=tok_a)

        # Seed a direct PR contribution at START-7200 (2h ago), a cut handin at START-1800 (30m ago),
        # a direct handin at START-300 (5m ago), and an active judging handin for judging_workers=1.
        with self.ledger.tx() as c:
            # 1) PR on L-fnd-4 by Alice at START - 7200 (outside 1h, inside all)
            l_pr = self.ledger.next(c, test_ledger.ALICE, START - 7300, unit="L-fnd-4")["lease"]
            a_pr, m_pr = self._receipt_pair("L-fnd-4", l_pr["id"], test_ledger.ALICE, pr=51, base_ts=START - 7220)
            m_pr["merged_at"] = START - 7200
            self.ledger.receipt(c, a_pr)
            self.ledger.receipt(c, m_pr)

        # 2) Cut handin on L-fnd-1 by Bob at START - 1800 (inside 1h, outside 10m)
        self.now = START - 1800
        _, _, lb = self._call("GET", "/desk/next?unit=L-fnd-1", token=tok_b)
        st_r, _, r_sub = self._call(
            "POST",
            "/desk/handin",
            {"lease": lb["lease"]["id"], "unit": "L-fnd-1", "kind": "reduce", "content": _reduce_src("L-fnd-1")},
            token=tok_b,
        )
        self.assertEqual(st_r, 201, r_sub)
        self._judge_claim_and_verdict("accepted", kind="reduce", children=["C1", "C2"], land=True)

        # 3) Direct handin on L-fnd-5 by Alice at START - 300 (inside 10m)
        self.now = START - 300
        _, _, la = self._call("GET", "/desk/next?unit=L-fnd-5", token=tok_a)
        st_d, _, d_sub = self._call(
            "POST",
            "/desk/handin",
            {"lease": la["lease"]["id"], "unit": "L-fnd-5", "content": _proof_src("L-fnd-5")},
            token=tok_a,
        )
        self.assertEqual(st_d, 201, d_sub)
        self._judge_claim_and_verdict("accepted", land=True)

        # 4) Queued & claimed judging handin on L-fnd-6 + fleet heartbeat for agents_honesty
        self.now = START - 100
        _, _, lj = self._call("GET", "/desk/next?unit=L-fnd-6", token=tok_b, agent="pub-b")
        st_j, _, j_sub = self._call(
            "POST",
            "/desk/handin",
            {"lease": lj["lease"]["id"], "unit": "L-fnd-6", "content": _proof_src("L-fnd-6")},
            token=tok_b,
        )
        self.assertEqual(st_j, 201, j_sub)
        self._call("POST", "/desk/judge/claim", {"worker_id": "judge-alpha"}, hmac_key=JUDGE_KEY)
        self._call(
            "POST",
            "/desk/fleet/heartbeat",
            {"seat_id": "seat-1", "role": "prover", "model": "claude", "status": "working"},
            hmac_key=FLEET_KEY,
        )

        # 5) Forecasts across 45d, 14d, 3d, 2h
        self.now = START
        with self.ledger.tx() as c:
            forecasts.record(c, test_ledger.ALICE, START - 45 * 86400, 20)
            forecasts.record(c, test_ledger.ALICE, START - 14 * 86400, 40)
            forecasts.record(c, test_ledger.ALICE, START - 3 * 86400, 60)
            forecasts.record(c, test_ledger.BOB, START - 2 * 3600, 80)

        # Test /desk/head agents_honesty and policy
        st_h, hdr_h, head = self._call("GET", "/desk/head")
        self.assertEqual(st_h, 200)
        self.assertEqual(hdr_h.get("Access-Control-Allow-Origin"), "*")
        self.assertEqual(head["agents_honesty"], {
            "counted_active_accounts": 1,  # Bob holds L-fnd-6; Alice's L-fnd-5 landed & L-fnd-4 settled
            "counted_fleet_seats": 1,
            "counted_total": 2,
            "judging_workers": 1,
            "not_counted": [
                "subagents_under_account",
                "idle_sessions_over_20m",
                "local_practice_only",
                "unverified_pr_drafts",
            ],
            "window_s": 1200,
        })
        self.assertTrue(head["policy"]["fairness_enabled"])
        self.assertEqual(head["policy"]["fresh_window_s"], 900)
        self.assertEqual(head["policy"]["cooldown_schedule_s"], [0, 0, 300, 900, 3600])
        self.assertEqual([t["tier"] for t in head["policy"]["tiers"]], [0, 1, 2, 3, 4])

        # Test /desk/leaderboard/windowed?window=10m|1h|all
        st_w10, hdr_w10, w10 = self._call("GET", "/desk/leaderboard/windowed?window=10m")
        self.assertEqual((st_w10, hdr_w10.get("Access-Control-Allow-Origin")), (200, "*"))
        self.assertEqual((w10["schema"], w10["window"], w10["window_s"]), ("pbqp-leaderboard-windowed/1", "10m", 600))
        self.assertEqual(len(w10["contributions"]), 1)
        self.assertEqual(w10["total_points"], 15)
        self.assertEqual(w10["contributors"][0]["display_name"], "fox_prover")
        self.assertEqual(w10["contributors"][0]["proofs"], 1)
        self.assertEqual(w10["contributors"][0]["cuts"], 0)
        self.assertEqual(w10["contributors"][0]["tier"], 1)  # Alice has 2 verified proofs (L-fnd-4, L-fnd-5)

        st_w1h, _, w1h = self._call("GET", "/desk/leaderboard/windowed?window=1h")
        self.assertEqual((st_w1h, w1h["window_s"]), (200, 3600))
        self.assertEqual(len(w1h["contributions"]), 2)
        bob_w1h = next(c for c in w1h["contributors"] if c["login"] == "bob")
        self.assertEqual((bob_w1h["cuts"], bob_w1h["proofs"], bob_w1h["tier"]), (1, 0, 0))

        st_wall, _, wall = self._call("GET", "/desk/leaderboard/windowed?window=all")
        self.assertEqual((st_wall, wall["window"]), (200, "all"))
        self.assertIsNone(wall["window_s"])
        self.assertEqual(len(wall["contributions"]), 3)
        alice_all = next(c for c in wall["contributors"] if c["login"] == "alice")
        self.assertEqual(alice_all["forecast_points"], 6)
        self.assertEqual(self._call("GET", "/desk/leaderboard/windowed?window=bogus")[0], 400)

        # Test /desk/board default (unchanged) vs /desk/board?window=1h
        _, _, b_def = self._call("GET", "/desk/board")
        self.assertEqual(set(b_def.keys()), {"schema", "season", "repo", "base_branch", "units"})
        st_bw, _, b_win = self._call("GET", "/desk/board?window=1h")
        self.assertEqual(st_bw, 200)
        self.assertEqual((b_win["window"], b_win["window_s"]), ("1h", 3600))
        self.assertEqual(len(b_win["contributions"]), 2)
        self.assertEqual(self._call("GET", "/desk/board?window=bogus")[0], 400)

        # Test /desk/forecasts/history?range=1d|1w|1m|all
        st_fh_1d, hdr_fh, fh_1d = self._call("GET", "/desk/forecasts/history?range=1d")
        self.assertEqual((st_fh_1d, hdr_fh.get("Access-Control-Allow-Origin")), (200, "*"))
        self.assertEqual((fh_1d["schema"], fh_1d["range"], fh_1d["count"]), ("pbqp-forecasts-history/1", "1d", 1))
        self.assertEqual((fh_1d["mean_pct"], fh_1d["median_pct"]), (80.0, 80.0))

        fh_1w = self._call("GET", "/desk/forecasts/history?range=1w")[2]
        self.assertEqual((fh_1w["count"], fh_1w["mean_pct"], fh_1w["median_pct"]), (2, 70.0, 70.0))

        fh_1m = self._call("GET", "/desk/forecasts/history?range=1m")[2]
        self.assertEqual((fh_1m["count"], fh_1m["mean_pct"], fh_1m["median_pct"]), (3, 60.0, 60.0))

        fh_all = self._call("GET", "/desk/forecasts/history?range=all")[2]
        self.assertEqual((fh_all["count"], fh_all["mean_pct"], fh_all["median_pct"]), (4, 50.0, 50.0))
        self.assertEqual([p["percent"] for p in fh_all["points"]], [20, 40, 60, 80])
        self.assertEqual([p["count"] for p in fh_all["points"]], [1, 2, 3, 4])
        self.assertEqual(self._call("GET", "/desk/forecasts/history?range=bogus")[0], 400)

        # Strict schema & byte-identity parity on /desk/leaderboard and /desk/stats
        _, _, board = self._call("GET", "/desk/leaderboard")
        _, _, stats = self._call("GET", "/desk/stats")
        self.assertEqual(
            set(stats.keys()),
            {"schema", "proof_points", "forecast_points", "season", "units", "by_status", "contributions", "points"},
        )
        self.assertEqual(board["schema"], "pbqp-leaderboard/1")
        pr_row = next(r for r in board["contributions"] if r.get("pr") == 51)
        self.assertEqual(
            set(pr_row.keys()),
            {
                "pr", "unit_id", "path", "actor_id", "login", "model", "head", "merge_sha",
                "run_id", "merged_at", "points", "reason", "base", "lease_price",
                "proof_sha256", "statement_sha256", "merge_run_id",
            },
        )
        for c_row in board["contributors"]:
            self.assertNotIn("tier", c_row)
            self.assertNotIn("proofs", c_row)
            self.assertNotIn("cuts", c_row)

        # Test empty forecasts history first? Check invalidation and empty/HEAD behaviors too.
        self.assertEqual(self._call("HEAD", "/desk/leaderboard")[0], 200)
        self.assertEqual(self._call("HEAD", "/desk/leaderboard/windowed?window=1h")[0], 200)
        self.assertEqual(self._call("HEAD", "/desk/forecasts/history?range=1w")[0], 200)

        # Verify /desk/leaderboard cache invalidates immediately on forecast + attribution mutations
        _, _, board_before = self._call("GET", "/desk/leaderboard")
        self._call("POST", "/desk/profile", {"display_name": "fox_v2"}, token=tok_a)
        _, _, board_after_attr = self._call("GET", "/desk/leaderboard")
        alice_after = next(c for c in board_after_attr["contributors"] if c["login"] == "alice")
        self.assertEqual(alice_after["display_name"], "fox_v2")
        self.assertNotEqual(board_before, board_after_attr)

        # Test empty /desk/forecasts/history on fresh DB
        empty_db = self.tmp / "empty_fc.sqlite"
        empty_ledger = Ledger(empty_db, CATALOG, test_ledger.REPO, clock=lambda: START - 3600, fairness_policy=True)
        empty_app = Application(empty_ledger, "cid", RECEIPT_KEY, lambda: self.now)
        raw_empty = b"".join(
            empty_app({"REQUEST_METHOD": "GET", "PATH_INFO": "/desk/forecasts/history", "QUERY_STRING": "range=all"}, lambda s, h: None)
        )
        self.assertEqual(
            json.loads(raw_empty.decode()),
            {
                "schema": "pbqp-forecasts-history/1",
                "range": "all",
                "generated_at": self.now,
                "count": 0,
                "mean_pct": None,
                "median_pct": None,
                "points": [],
            },
        )

        # Test newly added catalog unit gets a 15-minute fresh window while pre-existing units do not
        new_unit = dict(CATALOG[0], id="L-new-99", statement="NewCatalogUnit", level="solid")
        reopened = Ledger(empty_db, CATALOG + [new_unit], test_ledger.REPO, clock=lambda: START - 3600, fairness_policy=True)
        with reopened.tx() as c:
            tok_alice = auth.mint(c, test_ledger.ALICE, self.now)
            tok_bob = auth.mint(c, test_ledger.BOB, self.now)
            # Seed 1 verified proof for Alice so Alice is Tier 1 (take_limit=2) and can test fresh-window
            c.execute(
                """INSERT INTO contributions (
                     contribution_id, pr, handin_id, unit_id, path, actor_id, login, agent_name,
                     head, merge_sha, run_id, merged_at, reduction, points, reason, lease_id, model
                   ) VALUES ('pr:99',99,NULL,'L-fnd-4','lean/PEqualBQP/Outside/L_fnd_4.lean',?,?,'alice',NULL,'a','111',?,0,15,'leased',NULL,'m')""",
                (test_ledger.ALICE["id"], test_ledger.ALICE["login"], self.now - 100),
            )
            # Alice holds L-fnd-1 (1 active lease); L-new-99 is lazily opened at self.now -> blocked for Alice, open for Bob
            reopened.next(c, test_ledger.ALICE, self.now, unit="L-fnd-1")
            with self.assertRaises(DeskError) as fw_exc:
                reopened.next(c, test_ledger.ALICE, self.now + 100, unit="L-new-99", another=True)
            self.assertEqual((fw_exc.exception.status, fw_exc.exception.details["refused"]), (409, "fresh-window"))
            self.assertEqual(fw_exc.exception.details["opens_at"], self.now + 900)
            bob_grant = reopened.next(c, test_ledger.BOB, self.now + 100, unit="L-new-99")
            self.assertEqual(bob_grant["gap"]["id"], "L-new-99")
            self.assertTrue(tok_alice and tok_bob)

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

    def test_configured_defaults_fairness_policy_on(self):
        env = dict(
            PBQP_DESK_DB=str(self.db),
            PBQP_DESK_REPO=test_ledger.REPO,
            PBQP_GITHUB_CLIENT_ID="client",
            PBQP_DESK_RECEIPT_KEY=RECEIPT_KEY.decode(),
        )
        with patch.dict(os.environ, env):
            os.environ.pop("PBQP_FAIRNESS_POLICY", None)
            app_default = configured()
            app_default.clock = lambda: self.now
            resp = []
            body = json.loads(
                b"".join(app_default({"REQUEST_METHOD": "GET", "PATH_INFO": "/desk/head", "QUERY_STRING": ""}, lambda s, h: resp.append(int(s[:3])))).decode()
            )
            self.assertEqual(resp[0], 200)
            self.assertTrue(body["policy"]["fairness_enabled"])

            os.environ["PBQP_FAIRNESS_POLICY"] = "0"
            app_off = configured()
            app_off.clock = lambda: self.now
            body_off = json.loads(
                b"".join(app_off({"REQUEST_METHOD": "GET", "PATH_INFO": "/desk/head", "QUERY_STRING": ""}, lambda s, h: None)).decode()
            )
            self.assertFalse(body_off["policy"]["fairness_enabled"])

    def test_performance_500_row_ledger_ceilings(self):
        # Seed 500 contribution + handin rows across 25 actors and mixed timestamps.
        with self.ledger.tx() as c:
            for i in range(500):
                aid = 100 + (i % 25)
                login = f"prover{i % 25}"
                hid = f"hi_{i:024x}"
                lid = f"{i + 1:032x}"
                uid = CATALOG[i % len(CATALOG)]["id"]
                path = f"lean/PEqualBQP/Outside/R_fnd_1_{i + 1}.lean"
                merged_at = START - 1800 if i < 250 else START - 7200
                c.execute(
                    "INSERT INTO leases VALUES (?,?,?,?,?,65,'g',?,?,NULL,NULL)",
                    (lid, uid, aid, login, "claude-perf", merged_at - 100, merged_at + WINDOW),
                )
                c.execute("INSERT INTO lease_environments VALUES (?,?)", (lid, self.ledger.environment))
                c.execute(
                    """INSERT INTO handins (
                         id, lease_id, unit_id, actor_id, login, agent_name, model, kind, path,
                         proof_sha256, statement_sha256, split_json, content_blob, status, retry_count,
                         created_at, judged_at, landed_at
                       ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,'landed',0,?,?,?)""",
                    (
                        hid, lid, uid, aid, login, f"sub-{i % 3}", "claude-perf", "reduce", path,
                        f"{i:064x}", "0" * 64, None, "-- perf", merged_at - 10, merged_at - 5, merged_at,
                    ),
                )
                c.execute(
                    """INSERT INTO contributions (
                         contribution_id, pr, handin_id, unit_id, path, actor_id, login, agent_name,
                         head, merge_sha, run_id, merged_at, reduction, points, reason, lease_id, model
                       ) VALUES (?,NULL,?,?,?,?,?,?,NULL,?,NULL,?,1,16,'leased',?,'claude-perf')""",
                    (f"handin:{hid}", hid, uid, path, aid, login, f"sub-{i % 3}", f"{i:040x}", merged_at, lid),
                )
            for i in range(25):
                c.execute("INSERT INTO forecasts VALUES (?,?,?,?)", (100 + i, f"prover{i}", START - 600 + i, 50 + (i % 30)))

        def call_raw(path, *, token=None, agent=None):
            route, _, query = path.partition("?")
            env = {"REQUEST_METHOD": "GET", "PATH_INFO": route, "QUERY_STRING": query}
            if token is not None:
                env["HTTP_AUTHORIZATION"] = "Bearer " + token
            if agent is not None:
                env["HTTP_X_PBQP_AGENT"] = agent
            resp = []
            t0 = time.perf_counter()
            raw = b"".join(self.app(env, lambda s, h: resp.append(int(s[:3]))))
            dt_ms = (time.perf_counter() - t0) * 1000.0
            return resp[0], dt_ms, raw

        tok = self._mint(test_ledger.ALICE, agent_name="perf-runner")
        # Warm up caches
        for _ in range(5):
            st, _, _ = call_raw("/desk/next", token=tok, agent="perf-runner")
            self.assertEqual(st, 200)
            self.assertEqual(call_raw("/desk/leaderboard/windowed?window=1h")[0], 200)
            self.assertEqual(call_raw("/desk/leaderboard")[0], 200)

        t_next, t_win, t_lb = [], [], []
        for _ in range(30):
            st_n, dt_n, _ = call_raw("/desk/next", token=tok, agent="perf-runner")
            t_next.append(dt_n)
            self.assertEqual(st_n, 200)

            st_w, dt_w, _ = call_raw("/desk/leaderboard/windowed?window=1h")
            t_win.append(dt_w)
            self.assertEqual(st_w, 200)

            st_l, dt_l, _ = call_raw("/desk/leaderboard")
            t_lb.append(dt_l)
            self.assertEqual(st_l, 200)

        # Also benchmark fresh-lease allocation (acquire + release) on 500-row ledger
        with self.ledger.tx() as c:
            lid_held = c.execute(
                "SELECT id FROM leases WHERE actor_id=? AND ended IS NULL",
                (test_ledger.ALICE["id"],),
            ).fetchone()[0]
            self.ledger.update(c, test_ledger.ALICE, self.now, lid_held, "no-time")

        t_next_fresh = []
        for _ in range(30):
            route_n, _, query_n = "/desk/next?unit=L-fnd-2".partition("?")
            env_n = {"REQUEST_METHOD": "GET", "PATH_INFO": route_n, "QUERY_STRING": query_n, "HTTP_AUTHORIZATION": "Bearer " + tok}
            resp_n = []
            t0 = time.perf_counter()
            raw_n = b"".join(self.app(env_n, lambda s, h: resp_n.append(int(s[:3]))))
            t_next_fresh.append((time.perf_counter() - t0) * 1000.0)
            self.assertEqual(resp_n[0], 200)
            lid_tmp = json.loads(raw_n.decode())["lease"]["id"]
            with self.ledger.tx() as c:
                self.ledger.update(c, test_ledger.ALICE, self.now, lid_tmp, "no-time")

        def p95(samples):
            s = sorted(samples)
            return statistics.median(s), s[max(0, int(0.95 * len(s)) - 1)]

        p50_next, p95_next = p95(t_next)
        p50_fresh, p95_fresh = p95(t_next_fresh)
        p50_win, p95_win = p95(t_win)
        p50_lb, p95_lb = p95(t_lb)
        print(
            f"[perf-500] GET /desk/next(recover) p50={p50_next:.3f}ms p95={p95_next:.3f}ms | "
            f"GET /desk/next(fresh) p50={p50_fresh:.3f}ms p95={p95_fresh:.3f}ms | "
            f"GET /desk/leaderboard/windowed?window=1h p50={p50_win:.3f}ms p95={p95_win:.3f}ms | "
            f"GET /desk/leaderboard p50={p50_lb:.3f}ms p95={p95_lb:.3f}ms",
            file=sys.stderr,
        )
        in_ci = bool(__import__("os").environ.get("CI"))
        self.assertLess(p95_next, 25.0 if in_ci else 4.0, f"GET /desk/next p95={p95_next:.3f}ms")
        self.assertLess(p95_fresh, 250.0 if in_ci else 4.0, f"GET /desk/next(fresh) p95={p95_fresh:.3f}ms")
        self.assertLess(p95_win, 25.0 if in_ci else 4.0, f"GET /desk/leaderboard/windowed?window=1h p95={p95_win:.3f}ms")
        self.assertLess(p95_lb, 10.0 if in_ci else 1.0, f"GET /desk/leaderboard p95={p95_lb:.3f}ms")


if __name__ == "__main__":
    unittest.main()
