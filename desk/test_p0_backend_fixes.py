"""Regression tests for P0/P1 backend fixes: nested reduce parity, hide_login redaction,
stranded accepted timeout & raw reduce rejection, fair cool-down & slot guard, surplus PR#None
& withheld link fixes, and copy/pages.js ticker parity.
"""

from hashlib import sha256
import hmac
import io
import json
from pathlib import Path
import tempfile
import unittest

from desk import auth, content, export_static, fairness, forecasts, frozen, handins, pages, test_ledger
from desk.ledger import Ledger, WINDOW, digest
from desk.server import Application

ROOT = Path(__file__).resolve().parents[1]
CATALOG = test_ledger.CATALOG
RECEIPT_KEY = b"r" * 32
JUDGE_KEY = b"j" * 40
START = 1_800_000_000


def _proof_src(unit_id, tag="v1"):
    mod = unit_id.replace("-", "_")
    return f"import PEqualBQP.Defs\n\n-- {tag}\ntheorem PEqualBQP.Outside.{mod} : True := trivial\n"


def _reduce_src(unit_id, slot=1, tag="r1"):
    slug = unit_id[2:].replace("-", "_")
    return (
        "import PEqualBQP.Defs\n\n"
        f"-- {tag}\n"
        f"theorem PEqualBQP.Outside.R_{slug}_{slot} : True → True → True := by\n"
        "  intro h _\n"
        "  exact h\n"
    )


class P0BackendFixesTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.db = self.tmp / "desk.sqlite"
        self.now = START
        self.ledger = Ledger(
            self.db,
            CATALOG,
            test_ledger.REPO,
            clock=lambda: START - 20_000,
            fairness_policy=True,
        )
        self.app = Application(
            self.ledger,
            "test-cid",
            RECEIPT_KEY,
            lambda: self.now,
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
        if hdrs.get("Content-Type", "").startswith("application/json") and out:
            return status, hdrs, json.loads(out.decode("utf-8"))
        return status, hdrs, out.decode("utf-8")

    def _take(self, actor, unit_id, *, mode="check", another=False):
        with self.ledger.tx() as c:
            grant = self.ledger.next(c, actor, self.now, unit=unit_id, mode=mode, another=another)
        self.assertIsNotNone(grant["lease"], grant)
        return grant["lease"]

    def _land_handin(self, token, lease_id, unit_id, kind, content_src, *, children=None, commit_sha=None):
        st, _, sub = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease_id, "unit": unit_id, "kind": kind, "content": content_src},
            token=token,
        )
        self.assertEqual(st, 201, sub)
        st_c, _, claimed = self._call("POST", "/desk/judge/claim", {"worker_id": "w1"}, hmac_key=JUDGE_KEY)
        self.assertEqual(st_c, 200)
        hi = claimed["handin"]
        v = {
            "schema": "pbqp-verdict/1",
            "verdict": "accepted",
            "kind": kind,
            "proof_sha256": hi["proof_sha256"],
            "statement_sha256": hi["statement_sha256"],
            "fact": "ok",
            "fix": "",
        }
        if kind == "reduce":
            v["children"] = list(children)
        st_a, _, ares = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": hi["id"], "claim_token": hi["claim_token"], "status": "accepted", "verdict": v},
            hmac_key=JUDGE_KEY,
        )
        self.assertEqual(st_a, 200, ares)
        self.assertEqual(ares["status"], "accepted", ares)
        sha = commit_sha or sha256(f"{unit_id}:{hi['id']}".encode()).hexdigest()[:40]
        st_l, _, lres = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": hi["id"], "status": "landed", "landed_commit_sha": sha},
            hmac_key=JUDGE_KEY,
        )
        self.assertEqual(st_l, 200, lres)
        return sub, lres

    def _compose_cert(self, plan, unit_id):
        from desk import reductions

        stmt = self.ledger.units[unit_id]["statement"]
        return {
            "kind": "composed",
            "repo": test_ledger.REPO,
            "plan": frozen.fingerprint(plan),
            "revision": "c" * 40,
            "run_id": 9001,
            "proof_sha256": frozen.sha(reductions.composition(plan, stmt)[1]),
        }

    # 1. P0 #3 + P1 #10e: L-child-* reductions=False & frozen.validated_base_unit parity
    def test_handin_child_advertises_reductions_false_and_validates_with_frozen_base_unit(self):
        tok_a = self._mint(test_ledger.ALICE)
        tok_b = self._mint(test_ledger.BOB)
        l_a = self._take(test_ledger.ALICE, "L-fnd-1", mode="reduce")
        src = _reduce_src("L-fnd-1", slot=1)
        sub, _ = self._land_handin(tok_a, l_a["id"], "L-fnd-1", "reduce", src, children=["SubA", "SubB"])

        st_b, _, red_board = self._call("GET", "/desk/board?program=reduction")
        self.assertEqual(st_b, 200)
        kids = {u["statement"]: u for u in red_board["units"]}
        child_id = kids["SubA"]["id"]

        st_row, _, row = self._call("GET", f"/desk/row?gap={child_id}")
        self.assertEqual(st_row, 200)
        self.assertFalse(row["reductions"])

        # Prepare a minimal local checkout containing the exact landed reduction bytes and
        # verify frozen.validated_base_unit (used by tools/desk_client.py and proof_pr.py) accepts it!
        fake_root = self.tmp / "repo_root"
        for rel in frozen.CONFIG:
            p = fake_root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes((ROOT / rel).read_bytes())
        defs_dir = ROOT / "lean/PEqualBQP/Defs"
        if defs_dir.is_dir():
            for src_file in defs_dir.rglob("*.lean"):
                dst = fake_root / src_file.relative_to(ROOT)
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes(src_file.read_bytes())
        red_file = fake_root / sub["path"]
        red_file.parent.mkdir(parents=True, exist_ok=True)
        red_file.write_bytes(src.encode("utf-8"))

        env_ledger = Ledger(
            self.tmp / "env.sqlite",
            CATALOG,
            test_ledger.REPO,
            clock=lambda: START - 20_000,
            environment=frozen.environment(fake_root),
            fairness_policy=False,
        )
        env_app = Application(env_ledger, "test-cid", RECEIPT_KEY, lambda: self.now, judge_key=JUDGE_KEY)
        with env_ledger.tx() as c:
            env_tok = auth.mint(c, test_ledger.ALICE, self.now)
            env_lease = env_ledger.next(c, test_ledger.ALICE, self.now, unit="L-fnd-1", mode="reduce")["lease"]
            env_sub, _ = handins.submit(
                c, env_ledger, test_ledger.ALICE, {"lease": env_lease["id"], "unit": "L-fnd-1", "kind": "reduce", "content": src}, self.now
            )
            cl = handins.claim(c, env_ledger, {"worker_id": "w1"}, self.now)["handin"]
            handins.verdict(
                c,
                env_ledger,
                {
                    "handin_id": env_sub["id"],
                    "claim_token": cl["claim_token"],
                    "status": "accepted",
                    "verdict": {
                        "schema": "pbqp-verdict/1",
                        "verdict": "accepted",
                        "kind": "reduce",
                        "proof_sha256": cl["proof_sha256"],
                        "statement_sha256": cl["statement_sha256"],
                        "children": ["SubA", "SubB"],
                    },
                },
                self.now,
            )
            handins.verdict(
                c,
                env_ledger,
                {"handin_id": env_sub["id"], "status": "landed", "landed_commit_sha": "1" * 40},
                self.now,
            )
            env_child_id = frozen.child("SubA", ["PEqualBQP.Defs"], env_ledger.environment, False)["id"]
        resp = []
        env_row = json.loads(
            b"".join(
                env_app({"REQUEST_METHOD": "GET", "PATH_INFO": "/desk/row", "QUERY_STRING": f"gap={env_child_id}"}, lambda s, h: resp.append(s))
            ).decode("utf-8")
        )
        validated, origin = frozen.validated_base_unit(
            env_row, env_child_id, fake_root, {u["id"]: u for u in CATALOG}
        )
        self.assertEqual(validated["id"], env_child_id)
        self.assertFalse(validated["reductions"])
        self.assertEqual(origin["path"], env_sub["path"])
        self.assertTrue(env_tok)

        # Nested reduce is refused cleanly via both /desk/next and /desk/handin
        st_n, _, nres = self._call("GET", f"/desk/next?unit={child_id}&mode=reduce", token=tok_b)
        self.assertEqual(st_n, 200)
        self.assertIsNone(nres["gap"])
        self.assertIsNone(nres["lease"])

        l_direct = self._take(test_ledger.BOB, child_id)
        st_h, _, hres = self._call(
            "POST",
            "/desk/handin",
            {"lease": l_direct["id"], "unit": child_id, "kind": "reduce", "content": _reduce_src(child_id, slot=1)},
            token=tok_b,
        )
        self.assertEqual(st_h, 400, hres)

    # 2. P0 #4: hide_login privacy redaction in /desk/handins and /desk/leaderboard (incl. compositions)
    def test_hide_login_redacted_in_handins_and_leaderboard_including_compositions(self):
        bob = {"id": 22, "login": "bob-private-gh", "agent_name": "b1"}
        carol = {"id": 33, "login": "carol-private-gh", "agent_name": "c1"}
        tok_b = self._mint(bob, agent_name="b1")
        tok_c = self._mint(carol, agent_name="c1")

        self.assertEqual(
            self._call("POST", "/desk/profile", {"display_name": "shadow_bob", "hide_login": True}, token=tok_b)[0],
            200,
        )
        self.assertEqual(
            self._call("POST", "/desk/profile", {"display_name": None, "hide_login": True}, token=tok_c)[0],
            200,
        )

        # Bob lands a reduction on L-fnd-1, Bob and Carol prove children -> composed!
        l_cut = self._take(bob, "L-fnd-1", mode="reduce")
        self._land_handin(tok_b, l_cut["id"], "L-fnd-1", "reduce", _reduce_src("L-fnd-1", slot=1), children=["P1", "P2"])
        self._call("POST", "/desk/release", {"lease": l_cut["id"], "reason": "reduced"}, token=tok_b)

        _, _, red = self._call("GET", "/desk/board?program=reduction")
        kids = {u["statement"]: u for u in red["units"]}
        self.now += 10
        l_p1 = self._take(bob, kids["P1"]["id"])
        self._land_handin(tok_b, l_p1["id"], kids["P1"]["id"], "check", _proof_src(kids["P1"]["id"], "p1"))
        self.now += 10
        l_p2 = self._take(carol, kids["P2"]["id"])
        self._land_handin(tok_c, l_p2["id"], kids["P2"]["id"], "check", _proof_src(kids["P2"]["id"], "p2"))

        _, _, plans = self._call("GET", "/desk/compositions")
        self.assertEqual(len(plans), 1)
        plan_key = plans[0]
        _, _, plan = self._call("GET", f"/desk/compositions?plan={plan_key}")
        self.assertEqual(self._call("POST", "/desk/receipts", self._compose_cert(plan, "L-fnd-1"), hmac_key=RECEIPT_KEY)[0], 200)

        with self.ledger.tx() as c:
            forecasts.record(c, bob, self.now + 5, 40)
            forecasts.record(c, carol, self.now + 6, 60)

        # GET /desk/handins must redact raw logins, raw actor_ids, and populate display_name + hide_login
        st_hi, _, hi_view = self._call("GET", "/desk/handins")
        self.assertEqual(st_hi, 200)
        hi_raw = json.dumps(hi_view)
        self.assertNotIn("bob-private-gh", hi_raw)
        self.assertNotIn("carol-private-gh", hi_raw)
        landed_recent = [r for r in hi_view["recent"] if r["status"] == "landed"]
        self.assertEqual(len(landed_recent), 3)
        bob_hi = next(r for r in landed_recent if r.get("display_name") == "shadow_bob")
        self.assertIsNone(bob_hi["login"])
        self.assertTrue(bob_hi["hide_login"])
        self.assertLess(bob_hi["actor_id"], 0)
        self.assertNotEqual(bob_hi["actor_id"], bob["id"])
        carol_hi = next(r for r in landed_recent if r.get("display_name") is None)
        self.assertIsNone(carol_hi["login"])
        self.assertTrue(carol_hi["hide_login"])
        self.assertLess(carol_hi["actor_id"], 0)
        self.assertNotEqual(carol_hi["actor_id"], carol["id"])

        # GET /desk/leaderboard must redact contributors, contributions, forecasts, compositions
        st_lb, _, board = self._call("GET", "/desk/leaderboard")
        self.assertEqual(st_lb, 200)
        lb_raw = json.dumps(board)
        self.assertNotIn("bob-private-gh", lb_raw)
        self.assertNotIn("carol-private-gh", lb_raw)
        for section in ("contributors", "contributions", "forecasts"):
            for entry in board[section]:
                self.assertIsNone(entry["login"], (section, entry))
                self.assertTrue(entry["hide_login"], (section, entry))
                self.assertLess(entry["actor_id"], 0, (section, entry))
        for author in board["compositions"]["L-fnd-1"]["authors"]:
            self.assertIsNone(author["login"])
            self.assertTrue(author["hide_login"])
            self.assertLess(author["actor_id"], 0)
            if author["actor_id"] == bob_hi["actor_id"]:
                self.assertEqual(author["display_name"], "shadow_bob")

        # Reopen under a new environment -> archived_compositions authors must also be redacted!
        reopened = Ledger(self.db, CATALOG, test_ledger.REPO, environment="9" * 64, fairness_policy=True)
        app2 = Application(reopened, "test-cid", RECEIPT_KEY, lambda: self.now, judge_key=JUDGE_KEY)
        resp2 = []
        board2 = json.loads(
            b"".join(app2({"REQUEST_METHOD": "GET", "PATH_INFO": "/desk/leaderboard", "QUERY_STRING": ""}, lambda s, h: resp2.append(s))).decode()
        )
        raw2 = json.dumps(board2)
        self.assertNotIn("bob-private-gh", raw2)
        self.assertNotIn("carol-private-gh", raw2)
        for author in board2["archived_compositions"][plan_key]["authors"]:
            self.assertIsNone(author["login"])
            self.assertTrue(author["hide_login"])

    # 3. P0 #5b: Stranded accepted timeout == 5400s (90m > 85m worst-case 4-slot batch) + never fault accepted
    def test_accepted_land_timeout_4200_and_raw_reduce_policy_rejection(self):
        self.assertEqual(handins.ACCEPTED_LAND_TIMEOUT_S, 5400)
        self.assertEqual(handins.DEFAULT_CLAIM_LEASE_S, 4800)
        tok_a = self._mint(test_ledger.ALICE)
        l1 = self._take(test_ledger.ALICE, "L-fnd-1")
        st, _, sub = self._call(
            "POST",
            "/desk/handin",
            {"lease": l1["id"], "unit": "L-fnd-1", "content": _proof_src("L-fnd-1", "slow_sibling")},
            token=tok_a,
        )
        self.assertEqual(st, 201)
        _, _, cl = self._call("POST", "/desk/judge/claim", {"worker_id": "w1"}, hmac_key=JUDGE_KEY)
        hi = cl["handin"]
        self._call(
            "POST",
            "/desk/judge/verdict",
            {
                "handin_id": hi["id"],
                "claim_token": hi["claim_token"],
                "status": "accepted",
                "verdict": {
                    "schema": "pbqp-verdict/1",
                    "verdict": "accepted",
                    "kind": "check",
                    "proof_sha256": hi["proof_sha256"],
                    "statement_sha256": hi["statement_sha256"],
                },
            },
            hmac_key=JUDGE_KEY,
        )
        # At +5100s (85 min, full judge 70m + collect 5m + land 10m window) it must STILL remain accepted
        self.now += 5100
        _, _, cl_mid = self._call("POST", "/desk/judge/claim", {"worker_id": "w2"}, hmac_key=JUDGE_KEY)
        self.assertFalse(cl_mid["claimed"])
        # Even when retry_count == MAX_FAULT_RETRIES (e.g. 2 prior judge crashes before passing Lean 4),
        # crossing ACCEPTED_LAND_TIMEOUT_S (5400s) MUST requeue with land_retry and NEVER set terminal fault!
        with self.ledger.tx() as c:
            c.execute("UPDATE handins SET retry_count=? WHERE id=?", (handins.MAX_FAULT_RETRIES, sub["id"]))
        self.now += 300
        _, _, cl_late = self._call("POST", "/desk/judge/claim", {"worker_id": "w2"}, hmac_key=JUDGE_KEY)
        self.assertTrue(cl_late["claimed"])
        self.assertEqual(cl_late["handin"]["id"], sub["id"])
        with self.ledger.connect() as c:
            row = c.execute("SELECT status, retry_count, reason_code FROM handins WHERE id=?", (sub["id"],)).fetchone()
        self.assertEqual(row["status"], "judging")
        self.assertEqual(row["retry_count"], handins.MAX_FAULT_RETRIES)
        self.assertEqual(row["reason_code"], "land_retry")

        # Raw .lean reduce (no split_json) with over-fanout (3 children for Tier 0) and split-cycle
        # must cleanly transition to terminal status='rejected' instead of returning HTTP 400!
        tok_b = self._mint(test_ledger.BOB)
        lb = self._take(test_ledger.BOB, "L-fnd-2", mode="reduce")
        st_r1, _, r1 = self._call(
            "POST",
            "/desk/handin",
            {"lease": lb["id"], "unit": "L-fnd-2", "kind": "reduce", "content": _reduce_src("L-fnd-2", slot=1, tag="fan3")},
            token=tok_b,
        )
        self.assertEqual(st_r1, 201, r1)
        _, _, cr1 = self._call("POST", "/desk/judge/claim", {"worker_id": "w3"}, hmac_key=JUDGE_KEY)
        hr1 = cr1["handin"]
        st_v1, _, v1 = self._call(
            "POST",
            "/desk/judge/verdict",
            {
                "handin_id": hr1["id"],
                "claim_token": hr1["claim_token"],
                "status": "accepted",
                "verdict": {
                    "schema": "pbqp-verdict/1",
                    "verdict": "accepted",
                    "kind": "reduce",
                    "proof_sha256": hr1["proof_sha256"],
                    "statement_sha256": hr1["statement_sha256"],
                    "children": ["C1", "C2", "C3"],
                },
            },
            hmac_key=JUDGE_KEY,
        )
        self.assertEqual(st_v1, 200, v1)
        self.assertEqual((v1["status"], v1["reason_code"]), ("rejected", "over_fanout"))
        self.assertTrue(v1["fact"] and v1["fix"])

        # Cycle check on raw .lean reduce (repeating parent statement)
        parent_stmt = self.ledger.units["L-fnd-2"]["statement"]
        st_r2, _, r2 = self._call(
            "POST",
            "/desk/handin",
            {"lease": lb["id"], "unit": "L-fnd-2", "kind": "reduce", "content": _reduce_src("L-fnd-2", slot=2, tag="cyc")},
            token=tok_b,
        )
        self.assertEqual(st_r2, 201, r2)
        _, _, cr2 = self._call("POST", "/desk/judge/claim", {"worker_id": "w3"}, hmac_key=JUDGE_KEY)
        hr2 = cr2["handin"]
        st_v2, _, v2 = self._call(
            "POST",
            "/desk/judge/verdict",
            {
                "handin_id": hr2["id"],
                "claim_token": hr2["claim_token"],
                "status": "accepted",
                "verdict": {
                    "schema": "pbqp-verdict/1",
                    "verdict": "accepted",
                    "kind": "reduce",
                    "proof_sha256": hr2["proof_sha256"],
                    "statement_sha256": hr2["statement_sha256"],
                    "children": [parent_stmt, "OtherProp"],
                },
            },
            hmac_key=JUDGE_KEY,
        )
        self.assertEqual(st_v2, 200, v2)
        self.assertEqual((v2["status"], v2["reason_code"]), ("rejected", "split_cycle"))
        self.assertTrue(v2["fact"] and v2["fix"])

    # 4. P1 #9: Race-loss cooldown exclusion, honest in-flight cap 429, and active reduction slot collision guard
    def test_fair_cooldown_honest_inflight_cap_and_active_slot_collision(self):
        tok_a = self._mint(test_ledger.ALICE)
        tok_b = self._mint(test_ledger.BOB)
        la = self._take(test_ledger.ALICE, "L-fnd-1")

        # 3 consecutive race-loss rejections must NOT trigger cool-down!
        for idx, rc in enumerate(("path_already_exists", "superseded_before_land", "path_already_exists")):
            st, _, sub = self._call(
                "POST",
                "/desk/handin",
                {"lease": la["id"], "unit": "L-fnd-1", "content": _proof_src("L-fnd-1", f"race_{idx}")},
                token=tok_a,
            )
            self.assertEqual(st, 201, sub)
            _, _, cl = self._call("POST", "/desk/judge/claim", {"worker_id": "w1"}, hmac_key=JUDGE_KEY)
            hi = cl["handin"]
            self._call(
                "POST",
                "/desk/judge/verdict",
                {
                    "handin_id": hi["id"],
                    "claim_token": hi["claim_token"],
                    "status": "accepted",
                    "verdict": {
                        "schema": "pbqp-verdict/1",
                        "verdict": "accepted",
                        "kind": "check",
                        "proof_sha256": hi["proof_sha256"],
                        "statement_sha256": hi["statement_sha256"],
                    },
                },
                hmac_key=JUDGE_KEY,
            )
            st_rej, _, rres = self._call(
                "POST",
                "/desk/judge/verdict",
                {"handin_id": hi["id"], "status": "rejected", "reason_code": rc},
                hmac_key=JUDGE_KEY,
            )
            self.assertEqual((st_rej, rres["status"], rres["reason_code"]), (200, "rejected", rc))

        with self.ledger.tx() as c:
            cd = fairness.cooldown_info(c, test_ledger.ALICE["id"], self.now)
        self.assertEqual(cd["consecutive_rejections"], 0)
        self.assertFalse(cd["active"])
        self.assertIsNone(cd["cooldown_until"])

        # In-flight cap (Tier 0 = 3): 4th submission returns 429 with honest reason_code='in_flight_limit'
        for i in range(3):
            st, _, res = self._call(
                "POST",
                "/desk/handin",
                {"lease": la["id"], "unit": "L-fnd-1", "content": _proof_src("L-fnd-1", f"inflight_{i}")},
                token=tok_a,
            )
            self.assertEqual(st, 201, res)

        st4, _, err4 = self._call(
            "POST",
            "/desk/handin",
            {"lease": la["id"], "unit": "L-fnd-1", "content": _proof_src("L-fnd-1", "inflight_overflow")},
            token=tok_a,
        )
        self.assertEqual(st4, 429)
        self.assertEqual(err4["reason_code"], "in_flight_limit")
        self.assertEqual((err4["in_flight"], err4["in_flight_limit"]), (3, 3))
        self.assertNotIn("0 consecutive rejected", err4["fact"])
        self.assertNotIn("None", err4["fact"])
        self.assertIn("3", err4["fact"])

        # Active reduction slot collision guard on raw .lean naming R_<slug>_<N>
        lb = self._take(test_ledger.BOB, "L-fnd-2", mode="reduce")
        carol = {"id": 33, "login": "carol"}
        tok_c = self._mint(carol)
        src_slot1 = _reduce_src("L-fnd-2", slot=1, tag="bob_cut")
        st_b1, _, b1 = self._call(
            "POST",
            "/desk/handin",
            {"lease": lb["id"], "unit": "L-fnd-2", "kind": "reduce", "content": src_slot1},
            token=tok_b,
        )
        self.assertEqual(st_b1, 201, b1)
        self.assertEqual(b1["path"], "lean/PEqualBQP/Outside/R_fnd_2_1.lean")

        # Idempotent replay of exact same bytes on Bob's lease still returns 200
        st_idem, _, b1_idem = self._call(
            "POST",
            "/desk/handin",
            {"lease": lb["id"], "unit": "L-fnd-2", "kind": "reduce", "content": src_slot1},
            token=tok_b,
        )
        self.assertEqual(st_idem, 200, b1_idem)
        self.assertEqual(b1_idem["id"], b1["id"])

        # Different submission targeting R_fnd_2_1 while b1 is active must be refused cleanly with next free slot
        st_col, _, col_err = self._call(
            "POST",
            "/desk/handin",
            {"lease": lb["id"], "unit": "L-fnd-2", "kind": "reduce", "content": _reduce_src("L-fnd-2", slot=1, tag="bob_alt")},
            token=tok_b,
        )
        self.assertEqual(st_col, 409, col_err)
        self.assertEqual(col_err["reason_code"], "slot_taken")
        self.assertEqual(col_err["next_path"], "lean/PEqualBQP/Outside/R_fnd_2_2.lean")

        # Another actor (Carol) after Bob's lease expires also cannot collide on R_fnd_2_1
        self.now += WINDOW + 5
        lc = self._take(carol, "L-fnd-2", mode="reduce")
        st_col2, _, col_err2 = self._call(
            "POST",
            "/desk/handin",
            {"lease": lc["id"], "unit": "L-fnd-2", "kind": "reduce", "content": _reduce_src("L-fnd-2", slot=1, tag="carol_cut")},
            token=tok_c,
        )
        self.assertEqual(st_col2, 409, col_err2)
        self.assertEqual(col_err2["next_path"], "lean/PEqualBQP/Outside/R_fnd_2_2.lean")

        # Using slot 2 succeeds cleanly!
        st_ok2, _, c2 = self._call(
            "POST",
            "/desk/handin",
            {"lease": lc["id"], "unit": "L-fnd-2", "kind": "reduce", "content": _reduce_src("L-fnd-2", slot=2, tag="carol_cut2")},
            token=tok_c,
        )
        self.assertEqual(st_ok2, 201, c2)
        self.assertEqual(c2["path"], "lean/PEqualBQP/Outside/R_fnd_2_2.lean")

    # 5. P1 #10b: Surplus PR#None, comp_prs None leak, and github.com/withheld link fixes
    def test_surplus_handin_winner_comp_prs_none_guard_and_no_withheld_github_link(self):
        alice = test_ledger.ALICE
        bob = test_ledger.BOB
        carol = {"id": 33, "login": "carol"}
        dave = {"id": 44, "login": "dave-hidden-gh"}
        tok_a = self._mint(alice)
        tok_b = self._mint(bob)
        tok_c = self._mint(carol)
        tok_d = self._mint(dave)
        self.assertEqual(
            self._call("POST", "/desk/profile", {"display_name": None, "hide_login": True}, token=tok_d)[0],
            200,
        )

        # Land a direct hand-in proof on L-fnd-2 (winning_pr=None, winning_handin_id=sub_win['id'])
        l2 = self._take(alice, "L-fnd-2")
        sub_win, _ = self._land_handin(
            tok_a, l2["id"], "L-fnd-2", "check", _proof_src("L-fnd-2", "win"), commit_sha="2" * 40
        )

        # Land TWO hand-in reductions on L-fnd-1: Bob's cut (earlier) and Carol's cut (later).
        # Compose Carol's cut (so Bob's cut is NOT in comp["authors"] even though both have pr=None!).
        l1_b = self._take(bob, "L-fnd-1", mode="reduce")
        sub_b_cut, _ = self._land_handin(
            tok_b, l1_b["id"], "L-fnd-1", "reduce", _reduce_src("L-fnd-1", slot=1, tag="bcut"), children=["B1", "B2"], commit_sha="b" * 40
        )
        self._call("POST", "/desk/release", {"lease": l1_b["id"], "reason": "reduced"}, token=tok_b)
        self.now += 10
        l1_c = self._take(carol, "L-fnd-1", mode="reduce")
        sub_c_cut, _ = self._land_handin(
            tok_c, l1_c["id"], "L-fnd-1", "reduce", _reduce_src("L-fnd-1", slot=2, tag="ccut"), children=["C1", "C2"], commit_sha="c" * 40
        )
        self._call("POST", "/desk/release", {"lease": l1_c["id"], "reason": "reduced"}, token=tok_c)

        _, _, red = self._call("GET", "/desk/board?program=reduction")
        kids = {u["statement"]: u for u in red["units"]}
        for stmt in ("C1", "C2"):
            self.now += 10
            lk = self._take(alice, kids[stmt]["id"], another=True)
            self._land_handin(tok_a, lk["id"], kids[stmt]["id"], "check", _proof_src(kids[stmt]["id"], stmt))

        _, _, plans = self._call("GET", "/desk/compositions")
        plan_key = plans[0]
        _, _, plan = self._call("GET", f"/desk/compositions?plan={plan_key}")
        self.assertEqual(self._call("POST", "/desk/receipts", self._compose_cert(plan, "L-fnd-1"), hmac_key=RECEIPT_KEY)[0], 200)

        # Dave (hide_login=True, display_name=None, NOT in board["contributors"]) has accepted unmerged PRs on L-fnd-1 & L-fnd-2
        with self.ledger.tx() as c:
            for pr_no, uid, path in (
                (501, "L-fnd-1", "lean/PEqualBQP/Outside/L_fnd_1.lean"),
                (502, "L-fnd-2", "lean/PEqualBQP/Outside/L_fnd_2.lean"),
            ):
                self.ledger.receipt(
                    c,
                    {
                        "repo": test_ledger.REPO,
                        "pr": pr_no,
                        "head": f"{pr_no:040x}",
                        "base": "0" * 40,
                        "actor_id": dave["id"],
                        "login": dave["login"],
                        "path": path,
                        "sha256": f"{pr_no:064x}",
                        "kind": "accepted",
                        "environment": self.ledger.environment,
                        "unit": uid,
                        "run_id": 7000 + pr_no,
                        "head_seen_at": self.now + 10,
                        "statement_sha256": digest(self.ledger.units[uid]["statement"]),
                    },
                )

        st_s, _, surp = self._call("GET", "/desk/surplus")
        self.assertEqual(st_s, 200)
        by_uid = {r["unit_id"]: r for r in surp["surplus"]}
        # L-fnd-1 winner MUST be Carol's composed cut (NOT Bob's uncomposed surplus cut!)
        self.assertIsNone(by_uid["L-fnd-1"]["winning_pr"])
        self.assertEqual(by_uid["L-fnd-1"]["winning_handin_id"], sub_c_cut["id"])
        self.assertNotEqual(by_uid["L-fnd-1"]["winning_handin_id"], sub_b_cut["id"])
        self.assertEqual(by_uid["L-fnd-1"]["winning_commit_sha"], "c" * 40)
        # L-fnd-2 winner MUST be Alice's direct hand-in
        self.assertIsNone(by_uid["L-fnd-2"]["winning_pr"])
        self.assertEqual(by_uid["L-fnd-2"]["winning_handin_id"], sub_win["id"])
        self.assertEqual(by_uid["L-fnd-2"]["winning_commit_sha"], "2" * 40)

        # HTML pages & search index must NEVER render PR #None, /pull/None, or github.com/withheld!
        for route in ("/units/L-fnd-1", "/units/L-fnd-2", "/leaderboard", "/feed?kind=surplus"):
            st_h, _, html = self._call("GET", route)
            self.assertEqual(st_h, 200, route)
            self.assertNotIn("PR #None", html, route)
            self.assertNotIn("/pull/None", html, route)
            self.assertNotIn("github.com/withheld", html, route)
            self.assertNotIn("dave-hidden-gh", html, route)
        _, _, u2_html = self._call("GET", "/units/L-fnd-2?lang=en")
        self.assertIn(f"handin {sub_win['id'][:12]}", u2_html)

        _, _, head_shard = self._call("GET", "/desk/data/head.json")
        search_rel = head_shard["files"]["search"]
        _, _, search_doc = self._call("GET", f"/desk/data/{search_rel}")
        search_raw = json.dumps(search_doc)
        self.assertNotIn("PR #None", search_raw)
        self.assertIn(f"handin {sub_win['id'][:12]}", search_raw)

    # 6. P2 Copy & pages.js ticker parity
    def test_copy_and_pages_js_ticker_parity(self):
        for lang in ("zh", "en"):
            st_c, _, contrib_html = self._call("GET", f"/contributors?lang={lang}")
            self.assertEqual(st_c, 200)
            self.assertIn("Tier 0–4", contrib_html)
            self.assertNotIn("Tier 0–2", contrib_html)

            st_lb, _, lb_html = self._call("GET", f"/leaderboard?lang={lang}")
            self.assertEqual(st_lb, 200)
            self.assertIn("0..1", lb_html)
            self.assertNotIn("0..100", lb_html)

            st_home, _, home_html = self._call("GET", f"/?lang={lang}")
            self.assertEqual(st_home, 200)
            self.assertNotIn("<0..100>", home_html)

        js_src = (ROOT / "desk" / "pages.js").read_text(encoding="utf-8")
        for key in ("parent_already_solved", "already_composed", "not_live_at_submission", "practice"):
            self.assertIn(key, js_src)
        self.assertIn("' · handin ' + String(latest.handin_id).slice(0, 12)", js_src)

        self.assertEqual(pages.points_badge_text({"points": 0, "reason": "parent_already_solved"}, "en"), "parent already solved")
        self.assertEqual(pages.points_badge_text({"points": 0, "reason": "already_composed"}, "en"), "already composed")
        self.assertEqual(pages.points_badge_text({"points": 0, "reason": "not_live_at_submission"}, "en"), "lease expired at submit")
        self.assertEqual(pages.points_badge_text({"points": 0, "reason": "practice"}, "en"), "practice")

        notes = content.load_strategy_notes(ROOT)
        raw_notes = json.dumps(notes, ensure_ascii=False)
        for stale in ("11 题中已合入 7 题", "7 of 11", "L-end-4 已合入", "L-end-4 is landed"):
            self.assertNotIn(stale, raw_notes)


if __name__ == "__main__":
    unittest.main()
