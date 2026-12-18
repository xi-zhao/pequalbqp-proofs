"""Regression and concurrency tests for Tier 3 (Swarm Commander) and Tier 4 (Swarm Fleet)."""

from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import hmac
import io
import json
from pathlib import Path
from socketserver import ThreadingMixIn
import tempfile
import threading
import unittest
from urllib.error import HTTPError
from urllib.request import ProxyHandler, Request, build_opener
from wsgiref.simple_server import WSGIRequestHandler, WSGIServer, make_server

from desk import auth, fairness, test_ledger
from desk.ledger import Ledger, digest
from desk.server import Application

CATALOG = test_ledger.CATALOG
RECEIPT_KEY = b"r" * 32
FLEET_KEY = b"f" * 32
JUDGE_KEY = b"j" * 40
START = 1_800_000_000

NON_PRACTICE_PROVE_UNITS = [
    u["id"]
    for u in CATALOG
    if not u.get("practice_only") and u["kind"] == "prove" and u["level"] in ("warmup", "solid")
]


class _QuietHandler(WSGIRequestHandler):
    def log_message(self, *args):
        pass


class _ThreadingWSGIServer(ThreadingMixIn, WSGIServer):
    daemon_threads = True
    allow_reuse_address = True
    request_queue_size = 64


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


def _reduce_src(unit_id, slot=1):
    slug = unit_id[2:].replace("-", "_")
    return (
        "import PEqualBQP.Defs\n\n"
        f"theorem PEqualBQP.Outside.R_{slug}_{slot} : True → True → True := by\n"
        "  intro h1 _\n"
        "  exact h1\n"
    )


def _make_verdict(proof_sha256, statement_sha256, *, verdict="accepted", kind="check", reason_code=None, children=None):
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
        "fact": "bad proof" if verdict == "rejected" else "ok",
        "fix": "fix proof" if verdict == "rejected" else "",
    }


class FairnessSwarmTierTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.db = self.tmp / "desk.sqlite"
        self.now = START
        # Seed initial Season 1 units well before START so all catalog units are past fresh-window.
        self.ledger = Ledger(
            self.db,
            CATALOG,
            test_ledger.REPO,
            clock=lambda: START - 10_000,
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

    def _judge_claim_and_verdict(self, status_val, *, kind="check", children=None, land=False):
        st_c, _, claimed = self._call("POST", "/desk/judge/claim", {"worker_id": "judge-swarm"}, hmac_key=JUDGE_KEY)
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
            sha = sha256(f"{hi['id']}:{self.now}".encode()).hexdigest()[:40]
            st_l, _, lres = self._call(
                "POST",
                "/desk/judge/verdict",
                {"handin_id": hi["id"], "status": "landed", "landed_commit_sha": sha},
                hmac_key=JUDGE_KEY,
            )
            self.assertEqual(st_l, 200, lres)
            return hi, lres
        return hi, vres

    def _land_verified_proofs(self, token, unit_ids, *, agent="bootstrap"):
        for idx, uid in enumerate(unit_ids):
            st_n, _, nres = self._call("GET", f"/desk/next?unit={uid}", token=token, agent=agent)
            self.assertEqual(st_n, 200, (uid, nres))
            lid = nres["lease"]["id"]
            st_h, _, hres = self._call(
                "POST",
                "/desk/handin",
                {"lease": lid, "unit": uid, "content": _proof_src(uid, f"v_{idx}")},
                token=token,
                agent=agent,
            )
            self.assertEqual(st_h, 201, (uid, hres))
            self._judge_claim_and_verdict("accepted", land=True)

    def _concurrent_claims(self, token, worker_count, prefix):
        results = []
        with make_server(
            "127.0.0.1",
            0,
            self.app,
            server_class=_ThreadingWSGIServer,
            handler_class=_QuietHandler,
        ) as srv:
            th = threading.Thread(target=srv.serve_forever, daemon=True)
            th.start()
            try:
                base_url = f"http://127.0.0.1:{srv.server_port}"
                barrier = threading.Barrier(worker_count)

                opener = build_opener(ProxyHandler({}))

                def claim_one(idx):
                    agent = f"{prefix}-w{idx}"
                    req = Request(
                        f"{base_url}/desk/next?another=1&model=swarm-model",
                        headers={
                            "Authorization": f"Bearer {token}",
                            "X-PBQP-Agent": agent,
                        },
                    )
                    barrier.wait(timeout=10)
                    try:
                        with opener.open(req, timeout=10) as resp:
                            return resp.status, agent, json.loads(resp.read().decode("utf-8"))
                    except HTTPError as exc:
                        return exc.code, agent, json.loads(exc.read().decode("utf-8"))

                with ThreadPoolExecutor(max_workers=worker_count) as pool:
                    results = list(pool.map(claim_one, range(1, worker_count + 1)))
            finally:
                srv.shutdown()
                th.join()
        return results

    def test_tier_3_and_4_metadata_boundaries_and_policy_summary(self):
        self.assertEqual(fairness.INFLIGHT_LIMIT_BY_TIER, {0: 3, 1: 6, 2: 12, 3: 24, 4: 48})

        expected_t3_unlock = "6 verified proofs unlock Tier 3 Swarm Commander (8 concurrent leases, 24 in-flight hand-ins)"
        expected_t4_unlock = "12 verified proofs unlock Tier 4 Swarm Fleet (16 concurrent leases, 48 in-flight hand-ins)"

        cases = [
            (-1, 0, 1, 2, ["warmup", "solid"], "1 verified proof unlocks Tier 1 (hard units, 2 concurrent leases, 3-child splits)"),
            (0, 0, 1, 2, ["warmup", "solid"], "1 verified proof unlocks Tier 1 (hard units, 2 concurrent leases, 3-child splits)"),
            (1, 1, 2, 3, ["warmup", "solid", "hard"], "3 verified proofs unlock Tier 2 (open/endgame units, 4 concurrent leases, 4-child splits)"),
            (2, 1, 2, 3, ["warmup", "solid", "hard"], "3 verified proofs unlock Tier 2 (open/endgame units, 4 concurrent leases, 4-child splits)"),
            (3, 2, 4, 4, ["warmup", "solid", "hard", "open"], expected_t3_unlock),
            (5, 2, 4, 4, ["warmup", "solid", "hard", "open"], expected_t3_unlock),
            (6, 3, 8, 4, ["warmup", "solid", "hard", "open"], expected_t4_unlock),
            (7, 3, 8, 4, ["warmup", "solid", "hard", "open"], expected_t4_unlock),
            (11, 3, 8, 4, ["warmup", "solid", "hard", "open"], expected_t4_unlock),
            (12, 4, 16, 4, ["warmup", "solid", "hard", "open"], None),
            (13, 4, 16, 4, ["warmup", "solid", "hard", "open"], None),
            (50, 4, 16, 4, ["warmup", "solid", "hard", "open"], None),
        ]
        for proofs, exp_tier, exp_take, exp_fanout, exp_levels, exp_unlock in cases:
            with self.subTest(proofs=proofs):
                info = fairness.tier_for_proofs(proofs)
                self.assertEqual(info["tier"], exp_tier)
                self.assertEqual(info["verified_proofs"], max(0, proofs))
                self.assertEqual(info["take_limit"], exp_take)
                self.assertEqual(info["split_fanout"], exp_fanout)
                self.assertEqual(info["allowed_levels"], exp_levels)
                self.assertEqual(info["next_unlock"], exp_unlock)

        st_h, _, head = self._call("GET", "/desk/head")
        self.assertEqual(st_h, 200)
        self.assertEqual(
            head["policy"]["tiers"],
            [
                {"tier": 0, "min_proofs": 0, "take_limit": 1, "split_fanout": 2, "levels": ["warmup", "solid"]},
                {"tier": 1, "min_proofs": 1, "take_limit": 2, "split_fanout": 3, "levels": ["warmup", "solid", "hard"]},
                {"tier": 2, "min_proofs": 3, "take_limit": 4, "split_fanout": 4, "levels": ["warmup", "solid", "hard", "open"]},
                {"tier": 3, "min_proofs": 6, "take_limit": 8, "split_fanout": 4, "levels": ["warmup", "solid", "hard", "open"]},
                {"tier": 4, "min_proofs": 12, "take_limit": 16, "split_fanout": 4, "levels": ["warmup", "solid", "hard", "open"]},
            ],
        )

    def test_non_qualifying_work_cannot_unlock_tier_3_or_4_and_tiers_by_actor_batches_all_5_tiers(self):
        # Seed 5 verified direct proofs for Alice (Tier 2), plus practice, reduction cut, and unlanded accepted.
        tok_a = self._mint(test_ledger.ALICE, agent_name="a-main")
        # Leave L-fnd-1, L-fnd-2 open for cut / unlanded checks; use units from index 3 onward.
        seed_units = [u for u in NON_PRACTICE_PROVE_UNITS if u not in ("L-fnd-1", "L-fnd-2")]
        self._land_verified_proofs(tok_a, seed_units[:5], agent="a-main")

        # 1) Practice proof on L-sim-1 must NOT push 5 -> 6
        _, _, n_prac = self._call("GET", "/desk/next?unit=L-sim-1", token=tok_a, agent="a-main")
        self.assertEqual(
            self._call("POST", "/desk/handin", {"lease": n_prac["lease"]["id"], "unit": "L-sim-1", "content": _proof_src("L-sim-1")}, token=tok_a)[0],
            201,
        )
        self._judge_claim_and_verdict("accepted", land=True)
        self._call("POST", "/desk/release", {"lease": n_prac["lease"]["id"], "reason": "submitted"}, token=tok_a)

        # 2) Reduction cut on L-fnd-1 must NOT push 5 -> 6
        _, _, n_cut = self._call("GET", "/desk/next?unit=L-fnd-1", token=tok_a, agent="a-main")
        self.assertEqual(
            self._call(
                "POST",
                "/desk/handin",
                {"lease": n_cut["lease"]["id"], "unit": "L-fnd-1", "kind": "reduce", "content": _reduce_src("L-fnd-1")},
                token=tok_a,
            )[0],
            201,
        )
        self._judge_claim_and_verdict("accepted", kind="reduce", children=["True", "1 = 1"], land=True)
        self._call("POST", "/desk/release", {"lease": n_cut["lease"]["id"], "reason": "reduced"}, token=tok_a)

        # 3) Unlanded accepted proof on L-fnd-2 must NOT push 5 -> 6
        _, _, n_acc = self._call("GET", "/desk/next?unit=L-fnd-2", token=tok_a, agent="a-main")
        self.assertEqual(
            self._call("POST", "/desk/handin", {"lease": n_acc["lease"]["id"], "unit": "L-fnd-2", "content": _proof_src("L-fnd-2")}, token=tok_a)[0],
            201,
        )
        hi_acc, _ = self._judge_claim_and_verdict("accepted", land=False)

        _, _, me_still_t2 = self._call("GET", "/desk/agents/me", token=tok_a, agent="a-main")
        self.assertEqual((me_still_t2["tier_info"]["tier"], me_still_t2["tier_info"]["verified_proofs"]), (2, 5))
        self.assertEqual(me_still_t2["cooldown"]["in_flight_limit"], 12)

        # Landing the 6th verified proof unlocks Tier 3
        self.assertEqual(
            self._call(
                "POST",
                "/desk/judge/verdict",
                {"handin_id": hi_acc["id"], "status": "landed", "landed_commit_sha": "a" * 40},
                hmac_key=JUDGE_KEY,
            )[0],
            200,
        )
        _, _, me_t3 = self._call("GET", "/desk/agents/me", token=tok_a, agent="a-main")
        self.assertEqual((me_t3["tier_info"]["tier"], me_t3["tier_info"]["verified_proofs"]), (3, 6))
        self.assertEqual((me_t3["tier_info"]["take_limit"], me_t3["cooldown"]["in_flight_limit"]), (8, 24))

        # 11 verified proofs stays Tier 3; 12th unlocks Tier 4
        self._land_verified_proofs(tok_a, seed_units[5:10], agent="a-main")
        _, _, me_11 = self._call("GET", "/desk/agents/me", token=tok_a, agent="a-main")
        self.assertEqual((me_11["tier_info"]["tier"], me_11["tier_info"]["verified_proofs"]), (3, 11))
        self.assertEqual((me_11["tier_info"]["take_limit"], me_11["cooldown"]["in_flight_limit"]), (8, 24))

        self._land_verified_proofs(tok_a, seed_units[10:11], agent="a-main")
        _, _, me_t4 = self._call("GET", "/desk/agents/me", token=tok_a, agent="a-main")
        self.assertEqual((me_t4["tier_info"]["tier"], me_t4["tier_info"]["verified_proofs"]), (4, 12))
        self.assertEqual((me_t4["tier_info"]["take_limit"], me_t4["cooldown"]["in_flight_limit"]), (16, 48))
        self.assertIsNone(me_t4["tier_info"]["next_unlock"])

        # Seed other actors at Tiers 0, 1, 2, 3 alongside Alice (Tier 4) and verify tiers_by_actor()
        actors = [
            (201, "t0", 0, 0),
            (202, "t1", 2, 1),
            (203, "t2", 4, 2),
            (204, "t3", 9, 3),
        ]
        with self.ledger.tx() as c:
            for aid, login, cnt, _ in actors:
                for k in range(cnt):
                    uid = f"L-synth-{aid}-{k}"
                    path = f"lean/PEqualBQP/Outside/L_synth_{aid}_{k}.lean"
                    c.execute(
                        """INSERT INTO contributions (
                             contribution_id, pr, handin_id, unit_id, path, actor_id, login, agent_name,
                             head, merge_sha, run_id, merged_at, reduction, points, reason, lease_id, model
                           ) VALUES (?, ?, NULL, ?, ?, ?, ?, ?, NULL, ?, NULL, ?, 0, 45, 'leased', NULL, 'm')""",
                        (f"pr:{aid * 100 + k}", aid * 100 + k, uid, path, aid, login, login, "b" * 40, self.now - 100),
                    )
            batch = fairness.tiers_by_actor(c, [test_ledger.ALICE["id"], 201, 202, 203, 204])
        self.assertEqual(batch[201]["tier"], 0)
        self.assertEqual(batch[202]["tier"], 1)
        self.assertEqual(batch[203]["tier"], 2)
        self.assertEqual(batch[204]["tier"], 3)
        self.assertEqual(batch[test_ledger.ALICE["id"]]["tier"], 4)

    def test_tier_3_concurrent_multi_agent_leases_and_24_inflight_cap(self):
        tok = self._mint(test_ledger.ALICE, agent_name="swarm-t3-lead")
        # Leave L-fnd-1..3 open at the front of CATALOG so concurrent claims include prove units.
        seed_units = [u for u in NON_PRACTICE_PROVE_UNITS if u not in ("L-fnd-1", "L-fnd-2", "L-fnd-3")][:6]
        self._land_verified_proofs(tok, seed_units, agent="swarm-t3-lead")

        _, _, me = self._call("GET", "/desk/agents/me", token=tok, agent="swarm-t3-lead")
        self.assertEqual(me["tier_info"]["tier"], 3)
        self.assertEqual(me["tier_info"]["verified_proofs"], 6)
        self.assertEqual(me["tier_info"]["take_limit"], 8)
        self.assertEqual(me["tier_info"]["split_fanout"], 4)
        self.assertEqual(me["cooldown"]["in_flight_limit"], 24)
        self.assertEqual(
            me["tier_info"]["next_unlock"],
            "12 verified proofs unlock Tier 4 Swarm Fleet (16 concurrent leases, 48 in-flight hand-ins)",
        )

        # 9 concurrent sub-agents race for leases: exactly 8 succeed, 1 gets 409 take-limit!
        results = self._concurrent_claims(tok, 9, "swarm-t3")
        ok = [(ag, body) for st, ag, body in results if st == 200]
        blocked = [(ag, body) for st, ag, body in results if st == 409]
        self.assertEqual(len(ok), 8, results)
        self.assertEqual(len(blocked), 1, results)

        leased_units = {body["gap"]["id"] for _, body in ok}
        lease_ids = {body["lease"]["id"] for _, body in ok}
        self.assertEqual(len(leased_units), 8)
        self.assertEqual(len(lease_ids), 8)
        for _, body in ok:
            self.assertEqual(body["lease"]["tier_info"]["tier"], 3)
            self.assertEqual(body["lease"]["tier_info"]["take_limit"], 8)

        _, err9 = blocked[0]
        self.assertEqual(err9["refused"], "take-limit")
        self.assertEqual(err9["tier"], 3)
        self.assertEqual(err9["take_limit"], 8)
        self.assertEqual(err9["active_leases"], 8)
        self.assertIn("Tier 4", err9["next_unlock"])

        # Explicit 9th claim via /desk/next?unit=...&another=1 is also refused with 409 take-limit
        unused_unit = next(u for u in NON_PRACTICE_PROVE_UNITS if u not in seed_units and u not in leased_units)
        st_ex, _, err_ex = self._call("GET", f"/desk/next?unit={unused_unit}&another=1", token=tok, agent="swarm-t3-extra")
        self.assertEqual((st_ex, err_ex["refused"], err_ex["active_leases"]), (409, "take-limit", 8))

        # /desk/head honesty counts 1 active account across all 8 sub-agent leases
        _, _, head = self._call("GET", "/desk/head")
        self.assertEqual(head["agents_honesty"]["counted_active_accounts"], 1)
        self.assertEqual(head["agents_now"]["active_leases"], 8)

        # Tier 3 in-flight cap = 24 queued/judging hand-ins, 25th returns 429 cool-down
        prove_leases = [(body["gap"]["id"], body["lease"]["id"]) for _, body in ok if body["gap"]["kind"] == "prove"]
        self.assertTrue(prove_leases)
        for i in range(24):
            uid, lid = prove_leases[i % len(prove_leases)]
            st_sub, _, sub_res = self._call(
                "POST",
                "/desk/handin",
                {"lease": lid, "unit": uid, "content": _proof_src(uid, f"t3_q_{i}")},
                token=tok,
                agent=f"swarm-t3-w{(i % 8) + 1}",
            )
            self.assertEqual(st_sub, 201, (i, sub_res))

        _, _, me_full = self._call("GET", "/desk/agents/me", token=tok)
        self.assertEqual((me_full["cooldown"]["in_flight"], me_full["cooldown"]["in_flight_limit"]), (24, 24))
        self.assertTrue(me_full["cooldown"]["active"])

        uid0, lid0 = prove_leases[0]
        st_25, _, err_25 = self._call(
            "POST",
            "/desk/handin",
            {"lease": lid0, "unit": uid0, "content": _proof_src(uid0, "t3_q_24")},
            token=tok,
        )
        self.assertEqual((st_25, err_25["refused"]), (429, "cool-down"))

        # Accepting 1 queued hand-in drops in_flight to 23 and unblocks the next submission
        self._judge_claim_and_verdict("accepted", land=False)
        st_after, _, _ = self._call(
            "POST",
            "/desk/handin",
            {"lease": lid0, "unit": uid0, "content": _proof_src(uid0, "t3_q_after")},
            token=tok,
        )
        self.assertEqual(st_after, 201)

    def test_tier_4_concurrent_multi_agent_leases_and_48_inflight_cap(self):
        tok = self._mint(test_ledger.ALICE, agent_name="swarm-t4-lead")
        # Leave L-fnd-1..3 open at the front of CATALOG so concurrent claims include prove/reduce units.
        seed_units = [u for u in NON_PRACTICE_PROVE_UNITS if u not in ("L-fnd-1", "L-fnd-2", "L-fnd-3")][:12]
        self._land_verified_proofs(tok, seed_units, agent="swarm-t4-lead")

        _, _, me = self._call("GET", "/desk/agents/me", token=tok, agent="swarm-t4-lead")
        self.assertEqual(me["tier_info"]["tier"], 4)
        self.assertEqual(me["tier_info"]["verified_proofs"], 12)
        self.assertEqual(me["tier_info"]["take_limit"], 16)
        self.assertEqual(me["tier_info"]["split_fanout"], 4)
        self.assertEqual(me["cooldown"]["in_flight_limit"], 48)
        self.assertIsNone(me["tier_info"]["next_unlock"])

        # 17 concurrent sub-agents race for leases: exactly 16 succeed, 1 gets 409 take-limit!
        results = self._concurrent_claims(tok, 17, "swarm-t4")
        ok = [(ag, body) for st, ag, body in results if st == 200]
        blocked = [(ag, body) for st, ag, body in results if st == 409]
        self.assertEqual(len(ok), 16, results)
        self.assertEqual(len(blocked), 1, results)

        leased_units = {body["gap"]["id"] for _, body in ok}
        lease_ids = {body["lease"]["id"] for _, body in ok}
        self.assertEqual(len(leased_units), 16)
        self.assertEqual(len(lease_ids), 16)
        for _, body in ok:
            self.assertEqual(body["lease"]["tier_info"]["tier"], 4)
            self.assertEqual(body["lease"]["tier_info"]["take_limit"], 16)

        _, err17 = blocked[0]
        self.assertEqual(err17["refused"], "take-limit")
        self.assertEqual(err17["tier"], 4)
        self.assertEqual(err17["take_limit"], 16)
        self.assertEqual(err17["active_leases"], 16)
        self.assertIsNone(err17["next_unlock"])

        # Explicit 17th claim via /desk/next?unit=...&another=1 is also refused with 409 take-limit
        unused_unit = next(u for u in NON_PRACTICE_PROVE_UNITS if u not in seed_units and u not in leased_units)
        st_ex, _, err_ex = self._call("GET", f"/desk/next?unit={unused_unit}&another=1", token=tok, agent="swarm-t4-extra")
        self.assertEqual((st_ex, err_ex["refused"], err_ex["active_leases"]), (409, "take-limit", 16))

        # Tier 4 split_fanout remains capped at 4 (4 allowed, 5 blocked)
        reduce_leases = [(body["gap"]["id"], body["lease"]["id"]) for _, body in ok if body["gap"].get("reductions")]
        self.assertTrue(reduce_leases)
        ruid, rlid = reduce_leases[0]
        st_fan4, _, _ = self._call(
            "POST",
            "/desk/handin",
            {
                "lease": rlid,
                "unit": ruid,
                "kind": "reduce",
                "dry_run": True,
                "split_json": {
                    "pbqp_split": 1,
                    "parent": ruid,
                    "children": ["True", "1 = 1", "2 = 2", "3 = 3"],
                    "lean": _reduce_src(ruid),
                },
            },
            token=tok,
        )
        self.assertEqual(st_fan4, 200)
        st_fan5, _, err_fan5 = self._call(
            "POST",
            "/desk/handin",
            {
                "lease": rlid,
                "unit": ruid,
                "kind": "reduce",
                "dry_run": True,
                "split_json": {
                    "pbqp_split": 1,
                    "parent": ruid,
                    "children": ["True", "1 = 1", "2 = 2", "3 = 3", "4 = 4"],
                    "lean": _reduce_src(ruid),
                },
            },
            token=tok,
        )
        self.assertEqual((st_fan5, err_fan5["refused"]), (400, "over-fanout"))

        # Tier 4 in-flight cap = 48 queued/judging hand-ins, 49th returns 429 cool-down
        prove_leases = [(body["gap"]["id"], body["lease"]["id"]) for _, body in ok if body["gap"]["kind"] == "prove"]
        self.assertTrue(prove_leases)
        for i in range(48):
            uid, lid = prove_leases[i % len(prove_leases)]
            st_sub, _, sub_res = self._call(
                "POST",
                "/desk/handin",
                {"lease": lid, "unit": uid, "content": _proof_src(uid, f"t4_q_{i}")},
                token=tok,
                agent=f"swarm-t4-w{(i % 16) + 1}",
            )
            self.assertEqual(st_sub, 201, (i, sub_res))

        _, _, me_full = self._call("GET", "/desk/agents/me", token=tok)
        self.assertEqual((me_full["cooldown"]["in_flight"], me_full["cooldown"]["in_flight_limit"]), (48, 48))
        self.assertTrue(me_full["cooldown"]["active"])

        uid0, lid0 = prove_leases[0]
        st_49, _, err_49 = self._call(
            "POST",
            "/desk/handin",
            {"lease": lid0, "unit": uid0, "content": _proof_src(uid0, "t4_q_48")},
            token=tok,
        )
        self.assertEqual((st_49, err_49["refused"]), (429, "cool-down"))

        # Accepting 1 queued hand-in drops in_flight to 47 and allows the next hand-in
        self._judge_claim_and_verdict("accepted", land=False)
        st_after, _, _ = self._call(
            "POST",
            "/desk/handin",
            {"lease": lid0, "unit": uid0, "content": _proof_src(uid0, "t4_q_after")},
            token=tok,
        )
        self.assertEqual(st_after, 201)

        # Drain the 48 in-flight hand-ins, then confirm 2 consecutive rejections still trigger 300s cooldown at Tier 4
        while True:
            _, _, cl = self._call("POST", "/desk/judge/claim", {"worker_id": "drain"}, hmac_key=JUDGE_KEY)
            if not cl["claimed"]:
                break
            hi = cl["handin"]
            v = _make_verdict(hi["proof_sha256"], hi["statement_sha256"], verdict="accepted")
            st_acc, _, _ = self._call(
                "POST",
                "/desk/judge/verdict",
                {"handin_id": hi["id"], "claim_token": hi["claim_token"], "status": "accepted", "verdict": v},
                hmac_key=JUDGE_KEY,
            )
            self.assertEqual(st_acc, 200)

        for idx in range(2):
            st_r, _, res_r = self._call(
                "POST",
                "/desk/handin",
                {"lease": lid0, "unit": uid0, "content": _proof_src(uid0, f"t4_rej_{idx}")},
                token=tok,
            )
            self.assertEqual(st_r, 201, res_r)
            self._judge_claim_and_verdict("rejected")

        st_cd, _, err_cd = self._call(
            "POST",
            "/desk/handin",
            {"lease": lid0, "unit": uid0, "content": _proof_src(uid0, "t4_blocked_cd")},
            token=tok,
        )
        self.assertEqual((st_cd, err_cd["refused"], err_cd["retry_after_s"]), (429, "cool-down", 300))


if __name__ == "__main__":
    unittest.main()
