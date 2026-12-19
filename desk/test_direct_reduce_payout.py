"""Regression tests for P0-1: direct reduce hand-ins compose via Study, pay only on composition, and never duplicate-pay."""

from hashlib import sha256
import hmac
import importlib.util
import io
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from desk import auth, frozen, reductions, test_ledger
from desk.ledger import Ledger, WINDOW, digest
from desk.server import Application

CATALOG = test_ledger.CATALOG
RECEIPT_KEY = b"r" * 32
JUDGE_KEY = b"j" * 40
START = 1_800_000_000


def _check_lean(unit_id, tag="1"):
    stem = unit_id.replace("-", "_")
    return (
        "import PEqualBQP.Defs\n\n"
        f"-- {tag}\n"
        f"theorem PEqualBQP.Outside.{stem} : True := trivial\n"
    )


def _reduce_lean(unit_id, slot=1, tag="1"):
    slug = unit_id[2:].replace("-", "_")
    return (
        "import PEqualBQP.Defs\n\n"
        f"-- {tag}\n"
        f"theorem PEqualBQP.Outside.R_{slug}_{slot} : True → True → True := by\n"
        "  intro h1 _\n"
        "  exact h1\n"
    )


def _verdict_doc(proof_sha256, statement_sha256, *, kind, children=None):
    return {
        "schema": "pbqp-verdict/1",
        "verdict": "accepted",
        "kind": kind,
        "proof_sha256": proof_sha256,
        "statement_sha256": statement_sha256,
        "children": list(children or []),
        "fact": "ok",
        "fix": "",
    }


class DirectReducePayoutTests(unittest.TestCase):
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
            judge_key=JUDGE_KEY,
        )

    def _mint(self, actor):
        with self.ledger.tx() as c:
            return auth.mint(c, actor, self.now)

    def _call(self, method, path, body=None, *, token=None, hmac_key=None):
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
        if hmac_key is not None:
            ts = str(self.now)
            sig = hmac.new(hmac_key, ts.encode("ascii") + b"." + raw, sha256).hexdigest()
            env["HTTP_X_PBQP_TIMESTAMP"] = ts
            env["HTTP_X_PBQP_SIGNATURE"] = f"sha256={sig}"
        resp = []
        out = b"".join(self.app(env, lambda s, h: resp.append((int(s[:3]), dict(h)))))
        status = resp[0][0]
        content_type = resp[0][1].get("Content-Type", "")
        text = out.decode("utf-8")
        return status, json.loads(text) if "application/json" in content_type else text

    def _take(self, actor, uid, *, mode=None):
        with self.ledger.tx() as c:
            return self.ledger.next(c, actor, self.now, unit=uid, mode=mode)["lease"]

    def _submit_and_accept(self, token, lease_id, unit_id, kind, content, *, children=None):
        st, sub = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease_id, "unit": unit_id, "kind": kind, "content": content},
            token=token,
        )
        self.assertEqual(st, 201, sub)
        st_c, claimed = self._call("POST", "/desk/judge/claim", {"worker_id": "w1"}, hmac_key=JUDGE_KEY)
        self.assertEqual(st_c, 200)
        self.assertEqual(claimed["handin"]["id"], sub["id"])
        v = _verdict_doc(sub["proof_sha256"], sub["statement_sha256"], kind=kind, children=children)
        st_a, _ = self._call(
            "POST",
            "/desk/judge/verdict",
            {
                "handin_id": sub["id"],
                "claim_token": claimed["handin"]["claim_token"],
                "status": "accepted",
                "verdict": v,
            },
            hmac_key=JUDGE_KEY,
        )
        self.assertEqual(st_a, 200)
        return sub

    def _land_accepted(self, sub, unit_id, *, sha_tag="1"):
        commit_sha = sha256(f"{unit_id}:{sub['id']}:{sha_tag}".encode()).hexdigest()[:40]
        st_l, landed = self._call(
            "POST",
            "/desk/judge/verdict",
            {
                "handin_id": sub["id"],
                "status": "landed",
                "landed_commit_sha": commit_sha,
                "landed_at": self.now,
            },
            hmac_key=JUDGE_KEY,
        )
        self.assertEqual(st_l, 200)
        return landed

    def _land_handin(self, token, lease_id, unit_id, kind, content, *, children=None, sha_tag="1"):
        sub = self._submit_and_accept(token, lease_id, unit_id, kind, content, children=children)
        return sub, self._land_accepted(sub, unit_id, sha_tag=sha_tag)

    def _pr_pair(self, uid, actor, pr, *, lid=None, slot=None, children=None, opened_at=None, merged_at=None):
        stem = uid.replace("-", "_") if slot is None else f"R_{uid[2:].replace('-', '_')}_{slot}"
        stmt = self.ledger.units.get(uid, {}).get("statement")
        if stmt is None:
            with self.ledger.tx() as c:
                stmt = self.ledger.catalog(self.ledger.study(c))[uid]["statement"]
        common = dict(
            repo=test_ledger.REPO,
            pr=pr,
            actor_id=actor["id"],
            login=actor["login"],
            head=f"{pr:040x}",
            base="b" * 40,
            path=frozen.OUTSIDE + stem + ".lean",
            sha256=f"{pr:064x}",
            run_id=1000 + pr,
        )
        a = dict(
            common,
            kind="accepted",
            unit=uid,
            environment=self.ledger.environment,
            statement_sha256=digest(stmt),
            head_seen_at=opened_at or self.now,
            verdict_mode="reduce" if children is not None else "prove",
        )
        if children is not None:
            a["reduction"] = {
                "environment": self.ledger.environment,
                "imports": ["PEqualBQP.Defs"],
                "children": list(children),
                "statement": stmt,
                "practice_only": False,
            }
        m = dict(
            common,
            kind="merged",
            opened_at=opened_at or self.now,
            merged_at=merged_at or self.now,
            merge_sha=f"{pr + 100:040x}",
            lease_id=lid,
        )
        return a, m

    def _compose_cert(self, plan, parent_uid, run_id=901):
        stmt = self.ledger.units[parent_uid]["statement"]
        return {
            "kind": "composed",
            "repo": test_ledger.REPO,
            "plan": frozen.fingerprint(plan),
            "revision": "c" * 40,
            "run_id": run_id,
            "proof_sha256": frozen.sha(reductions.composition(plan, stmt)[1]),
        }

    def test_direct_reduce_handin_awaits_composition_then_settles_with_direct_children(self):
        tok_a = self._mint(test_ledger.ALICE)
        tok_b = self._mint(test_ledger.BOB)
        carol = {"id": 33, "login": "carol"}
        tok_c = self._mint(carol)

        l_a = self._take(test_ledger.ALICE, "L-fnd-1", mode="reduce")
        sub_r, land_r = self._land_handin(
            tok_a, l_a["id"], "L-fnd-1", "reduce", _reduce_lean("L-fnd-1", slot=1), children=["True", "1 = 1"]
        )
        self.assertEqual((land_r["points"], land_r["reason"]), (0, "awaiting_composition"))

        _, board0 = self._call("GET", "/desk/leaderboard")
        self.assertEqual(board0["total_points"], 0)
        self.assertEqual(board0["compositions"], {})
        self.assertEqual(self._call("GET", "/desk/compositions")[1], [])
        self.assertEqual(self._call("GET", "/desk/row?gap=L-fnd-1")[1]["status"], "leased")
        with self.ledger.tx() as c:
            self.ledger.update(c, test_ledger.ALICE, self.now, l_a["id"], "reduced")
        self.assertEqual(self._call("GET", "/desk/row?gap=L-fnd-1")[1]["status"], "open")

        _, red_board = self._call("GET", "/desk/board?program=reduction")
        kids = {u["statement"]: u for u in red_board["units"]}
        self.assertEqual(set(kids), {"True", "1 = 1"})

        self.now += 10
        l_b = self._take(test_ledger.BOB, kids["True"]["id"])
        _, land_c1 = self._land_handin(
            tok_b, l_b["id"], kids["True"]["id"], "check", _check_lean(kids["True"]["id"])
        )
        self.assertEqual((land_c1["points"], land_c1["reason"]), (45, "leased"))
        self.assertEqual(self._call("GET", "/desk/compositions")[1], [])

        self.now += 10
        l_c = self._take(carol, kids["1 = 1"]["id"])
        _, land_c2 = self._land_handin(
            tok_c, l_c["id"], kids["1 = 1"]["id"], "check", _check_lean(kids["1 = 1"]["id"])
        )
        self.assertEqual((land_c2["points"], land_c2["reason"]), (45, "leased"))

        _, ready_keys = self._call("GET", "/desk/compositions")
        self.assertEqual(len(ready_keys), 1)
        plan_key = ready_keys[0]
        st_p, plan = self._call("GET", f"/desk/compositions?plan={plan_key}")
        self.assertEqual(st_p, 200)
        self.assertEqual(plan["parent"], "L-fnd-1")
        self.assertEqual(len(plan["inputs"]), 3)
        self.assertEqual(plan["inputs"][0]["path"], sub_r["path"])
        self.assertEqual(plan["inputs"][0]["sha256"], sub_r["proof_sha256"])

        repo_root = Path(__file__).resolve().parents[1]
        spec = importlib.util.spec_from_file_location("pbqp_proof_pr_test", repo_root / ".github" / "scripts" / "proof_pr.py")
        proof_pr = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(proof_pr)
        comp_root = self.tmp / "compose_repo"
        for rel in ("units/season-1.json", "tools/file-guard.py"):
            dst = comp_root / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(repo_root / rel, dst)
        for p_rel, src_text in (
            (sub_r["path"], _reduce_lean("L-fnd-1", slot=1)),
            (plan["inputs"][1]["path"], _check_lean(kids["True"]["id"])),
            (plan["inputs"][2]["path"], _check_lean(kids["1 = 1"]["id"])),
        ):
            dst = comp_root / p_rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(src_text, encoding="utf-8")
        comp_work = self.tmp / "compose_work"
        comp_work.mkdir()
        with patch.object(proof_pr.frozen, "environment", return_value=self.ledger.environment):
            meta = proof_pr.prepare_composition(comp_work, plan_key, plan, root=comp_root)
        self.assertEqual(meta["modes"], ["check"])
        self.assertEqual(meta["plan"], plan)

        cert = self._compose_cert(plan, "L-fnd-1")
        st_cert, cert_res = self._call("POST", "/desk/receipts", cert, hmac_key=RECEIPT_KEY)
        self.assertEqual((st_cert, cert_res["state"]), (200, "recorded"))

        _, board1 = self._call("GET", "/desk/leaderboard")
        self.assertEqual(board1["total_points"], 16 + 45 + 45)
        self.assertEqual(board1["compositions"]["L-fnd-1"]["plan"], plan_key)
        self.assertEqual(len(board1["compositions"]["L-fnd-1"]["authors"]), 3)
        alice_row = next(r for r in board1["contributions"] if r.get("handin_id") == sub_r["id"])
        self.assertEqual((alice_row["points"], alice_row["reason"]), (16, "leased"))
        self.assertEqual(self._call("GET", "/desk/compositions")[1], [])
        self.assertEqual(self._call("GET", "/desk/row?gap=L-fnd-1")[1]["status"], "landed")

        self.assertEqual(self._call("GET", "/leaderboard")[0], 200)
        self.assertEqual(self._call("GET", "/desk/surplus")[0], 200)

    def test_direct_reduce_handin_composes_with_mixed_pr_and_handin_children(self):
        tok_a = self._mint(test_ledger.ALICE)
        tok_b = self._mint(test_ledger.BOB)
        carol = {"id": 33, "login": "carol"}

        l_a = self._take(test_ledger.ALICE, "L-fnd-1", mode="reduce")
        sub_r, land_r = self._land_handin(
            tok_a, l_a["id"], "L-fnd-1", "reduce", _reduce_lean("L-fnd-1", slot=1), children=["True", "1 = 1"]
        )
        self.assertEqual((land_r["points"], land_r["reason"]), (0, "awaiting_composition"))

        _, red_board = self._call("GET", "/desk/board?program=reduction")
        kids = {u["statement"]: u for u in red_board["units"]}

        self.now += 10
        l_b = self._take(test_ledger.BOB, kids["True"]["id"])
        self._land_handin(tok_b, l_b["id"], kids["True"]["id"], "check", _check_lean(kids["True"]["id"]))

        self.now += 10
        l_c = self._take(carol, kids["1 = 1"]["id"])
        a_c, m_c = self._pr_pair(kids["1 = 1"]["id"], carol, pr=55, lid=l_c["id"])
        self._call("POST", "/desk/receipts", a_c, hmac_key=RECEIPT_KEY)
        self._call("POST", "/desk/receipts", m_c, hmac_key=RECEIPT_KEY)

        _, ready_keys = self._call("GET", "/desk/compositions")
        self.assertEqual(len(ready_keys), 1)
        _, plan = self._call("GET", f"/desk/compositions?plan={ready_keys[0]}")
        self._call("POST", "/desk/receipts", self._compose_cert(plan, "L-fnd-1"), hmac_key=RECEIPT_KEY)

        _, board = self._call("GET", "/desk/leaderboard")
        self.assertEqual(board["total_points"], 16 + 45 + 45)
        alice_row = next(r for r in board["contributions"] if r.get("handin_id") == sub_r["id"])
        self.assertEqual((alice_row["points"], alice_row["reason"]), (16, "leased"))

    def test_pr_cut_composes_with_direct_check_handin_children(self):
        tok_b = self._mint(test_ledger.BOB)
        carol = {"id": 33, "login": "carol"}
        tok_c = self._mint(carol)

        l_a = self._take(test_ledger.ALICE, "L-fnd-1", mode="reduce")
        a_r, m_r = self._pr_pair("L-fnd-1", test_ledger.ALICE, pr=11, lid=l_a["id"], slot=1, children=["True", "1 = 1"])
        self._call("POST", "/desk/receipts", a_r, hmac_key=RECEIPT_KEY)
        self._call("POST", "/desk/receipts", m_r, hmac_key=RECEIPT_KEY)

        _, red_board = self._call("GET", "/desk/board?program=reduction")
        kids = {u["statement"]: u for u in red_board["units"]}

        self.now += 10
        l_b = self._take(test_ledger.BOB, kids["True"]["id"])
        self._land_handin(tok_b, l_b["id"], kids["True"]["id"], "check", _check_lean(kids["True"]["id"]))
        self.now += 10
        l_c = self._take(carol, kids["1 = 1"]["id"])
        self._land_handin(tok_c, l_c["id"], kids["1 = 1"]["id"], "check", _check_lean(kids["1 = 1"]["id"]))

        _, ready_keys = self._call("GET", "/desk/compositions")
        self.assertEqual(len(ready_keys), 1)
        _, plan = self._call("GET", f"/desk/compositions?plan={ready_keys[0]}")
        self._call("POST", "/desk/receipts", self._compose_cert(plan, "L-fnd-1"), hmac_key=RECEIPT_KEY)

        _, board = self._call("GET", "/desk/leaderboard")
        self.assertEqual(board["total_points"], 16 + 45 + 45)
        self.assertEqual(board["compositions"]["L-fnd-1"]["authors"][0]["pr"], 11)

    def test_earlier_created_reduce_handin_landing_after_direct_pr_cannot_duplicate_payout(self):
        tok_a = self._mint(test_ledger.ALICE)

        l_a = self._take(test_ledger.ALICE, "L-fnd-1", mode="reduce")
        sub_r = self._submit_and_accept(
            tok_a, l_a["id"], "L-fnd-1", "reduce", _reduce_lean("L-fnd-1", slot=1), children=["True", "1 = 1"]
        )

        self.now = START + WINDOW + 10
        l_b = self._take(test_ledger.BOB, "L-fnd-1")
        a_b, m_b = self._pr_pair("L-fnd-1", test_ledger.BOB, pr=21, lid=l_b["id"], opened_at=self.now, merged_at=self.now + 5)
        self._call("POST", "/desk/receipts", a_b, hmac_key=RECEIPT_KEY)
        _, pr_res = self._call("POST", "/desk/receipts", m_b, hmac_key=RECEIPT_KEY)
        self.assertEqual((pr_res["points"], pr_res["reason"]), (65, "leased"))

        self.now += 20
        land_r = self._land_accepted(sub_r, "L-fnd-1", sha_tag="late")
        self.assertEqual((land_r["points"], land_r["reason"]), (0, "surplus_cut"))

        _, board = self._call("GET", "/desk/leaderboard")
        self.assertEqual(board["total_points"], 65)
        self.assertEqual(self._call("GET", "/desk/board?program=reduction")[1]["units"], [])

    def test_earlier_created_reduce_handin_landing_after_three_pr_cuts_loses_slot_order(self):
        tok_a = self._mint(test_ledger.ALICE)
        l_a = self._take(test_ledger.ALICE, "L-fnd-1", mode="reduce")
        sub_r = self._submit_and_accept(
            tok_a, l_a["id"], "L-fnd-1", "reduce", _reduce_lean("L-fnd-1", slot=9), children=["H1", "H2"]
        )

        for i in range(1, 4):
            self.now += WINDOW + 10
            actor = {"id": 200 + i, "login": f"pr_cutter_{i}"}
            lid = self._take(actor, "L-fnd-1", mode="reduce")["id"]
            a_p, m_p = self._pr_pair(
                "L-fnd-1", actor, pr=30 + i, lid=lid, slot=i, children=[f"P_{i}", f"Q_{i}"]
            )
            self._call("POST", "/desk/receipts", a_p, hmac_key=RECEIPT_KEY)
            self._call("POST", "/desk/receipts", m_p, hmac_key=RECEIPT_KEY)

        self.now += 10
        land_r = self._land_accepted(sub_r, "L-fnd-1", sha_tag="slot4")
        self.assertEqual((land_r["points"], land_r["reason"]), (0, "surplus_cut"))
        _, red_board = self._call("GET", "/desk/board?program=reduction")
        self.assertEqual({u["statement"] for u in red_board["units"]}, {"P_1", "Q_1", "P_2", "Q_2", "P_3", "Q_3"})

    def test_direct_check_retires_reduce_handin_children_and_blocks_late_child_payout(self):
        tok_a = self._mint(test_ledger.ALICE)
        tok_b = self._mint(test_ledger.BOB)
        carol = {"id": 33, "login": "carol"}
        tok_c = self._mint(carol)

        l_a = self._take(test_ledger.ALICE, "L-fnd-1", mode="reduce")
        self._land_handin(
            tok_a, l_a["id"], "L-fnd-1", "reduce", _reduce_lean("L-fnd-1", slot=1), children=["RetA", "RetB"]
        )
        with self.ledger.tx() as c:
            self.ledger.update(c, test_ledger.ALICE, self.now, l_a["id"], "reduced")
        _, red_board = self._call("GET", "/desk/board?program=reduction")
        kids = {u["statement"]: u for u in red_board["units"]}

        self.now += 10
        l_b = self._take(test_ledger.BOB, kids["RetA"]["id"])
        sub_b = self._submit_and_accept(
            tok_b, l_b["id"], kids["RetA"]["id"], "check", _check_lean(kids["RetA"]["id"])
        )

        self.now += 10
        l_c = self._take(carol, "L-fnd-1")
        _, land_c = self._land_handin(tok_c, l_c["id"], "L-fnd-1", "check", _check_lean("L-fnd-1"))
        self.assertEqual((land_c["points"], land_c["reason"]), (65, "leased"))
        self.assertEqual(self._call("GET", f"/desk/row?gap={kids['RetA']['id']}")[1]["status"], "withdrawn")

        self.now += 10
        land_b = self._land_accepted(sub_b, kids["RetA"]["id"])
        self.assertEqual((land_b["points"], land_b["reason"]), (0, "parent_already_solved"))
        self.assertEqual(self._call("GET", "/desk/leaderboard")[1]["total_points"], 65)

    def test_reduce_handin_dedup_three_slot_cap_and_competing_routes(self):
        actors = [{"id": 100 + i, "login": f"actor{i}"} for i in range(5)]
        tokens = [self._mint(a) for a in actors]

        l0_1 = self._take(actors[0], "L-fnd-1", mode="reduce")
        _, r0_1 = self._land_handin(
            tokens[0], l0_1["id"], "L-fnd-1", "reduce", _reduce_lean("L-fnd-1", slot=1), children=["P1", "Q1"]
        )
        self.assertEqual((r0_1["points"], r0_1["reason"]), (0, "awaiting_composition"))

        with self.ledger.tx() as c:
            self.ledger.update(c, actors[0], self.now, l0_1["id"], "reduced")
        self.now += 10
        l0_2 = self._take(actors[0], "L-fnd-1", mode="reduce")
        _, r0_2 = self._land_handin(
            tokens[0], l0_2["id"], "L-fnd-1", "reduce", _reduce_lean("L-fnd-1", slot=2), children=["P2", "Q2"]
        )
        self.assertEqual((r0_2["points"], r0_2["reason"]), (0, "surplus_cut"))
        with self.ledger.tx() as c:
            self.ledger.update(c, actors[0], self.now, l0_2["id"], "reduced")

        self.now += 10
        l1 = self._take(actors[1], "L-fnd-1", mode="reduce")
        _, r1 = self._land_handin(
            tokens[1], l1["id"], "L-fnd-1", "reduce", _reduce_lean("L-fnd-1", slot=3), children=["Q1", "P1"]
        )
        self.assertEqual((r1["points"], r1["reason"]), (0, "surplus_cut"))
        with self.ledger.tx() as c:
            self.ledger.update(c, actors[1], self.now, l1["id"], "reduced")

        self.now += 10
        l2 = self._take(actors[2], "L-fnd-1", mode="reduce")
        a2, m2 = self._pr_pair("L-fnd-1", actors[2], pr=41, lid=l2["id"], slot=4, children=["P3", "Q3"])
        self._call("POST", "/desk/receipts", a2, hmac_key=RECEIPT_KEY)
        self._call("POST", "/desk/receipts", m2, hmac_key=RECEIPT_KEY)
        with self.ledger.tx() as c:
            self.ledger.update(c, actors[2], self.now, l2["id"], "submitted")

        self.now += 10
        l3 = self._take(actors[3], "L-fnd-1", mode="reduce")
        sub3, r3 = self._land_handin(
            tokens[3], l3["id"], "L-fnd-1", "reduce", _reduce_lean("L-fnd-1", slot=5), children=["P4", "Q4"]
        )
        self.assertEqual((r3["points"], r3["reason"]), (0, "awaiting_composition"))
        with self.ledger.tx() as c:
            self.ledger.update(c, actors[3], self.now, l3["id"], "reduced")

        self.now += 10
        l4 = self._take(actors[4], "L-fnd-1", mode="reduce")
        _, r4 = self._land_handin(
            tokens[4], l4["id"], "L-fnd-1", "reduce", _reduce_lean("L-fnd-1", slot=6), children=["P5", "Q5"]
        )
        self.assertEqual((r4["points"], r4["reason"]), (0, "surplus_cut"))
        with self.ledger.tx() as c:
            self.ledger.update(c, actors[4], self.now, l4["id"], "reduced")

        _, red_board = self._call("GET", "/desk/board?program=reduction")
        kids = {u["statement"]: u for u in red_board["units"]}
        self.assertEqual(set(kids), {"P1", "Q1", "P3", "Q3", "P4", "Q4"})

        self.now += 10
        l_late = self._take(actors[4], "L-fnd-1")
        sub_late = self._submit_and_accept(tokens[4], l_late["id"], "L-fnd-1", "check", _check_lean("L-fnd-1"))

        for idx, stmt in enumerate(("P4", "Q4")):
            self.now += 10
            l_k = self._take(actors[idx], kids[stmt]["id"])
            self._land_handin(tokens[idx], l_k["id"], kids[stmt]["id"], "check", _check_lean(kids[stmt]["id"]))

        (plan_key,) = self._call("GET", "/desk/compositions")[1]
        _, plan = self._call("GET", f"/desk/compositions?plan={plan_key}")
        self._call("POST", "/desk/receipts", self._compose_cert(plan, "L-fnd-1"), hmac_key=RECEIPT_KEY)

        self.now += 10
        land_late = self._land_accepted(sub_late, "L-fnd-1", sha_tag="late_direct")
        self.assertEqual((land_late["points"], land_late["reason"]), (0, "already_composed"))

        _, board = self._call("GET", "/desk/leaderboard")
        self.assertEqual(board["total_points"], 16 + 45 + 45)
        by_key = {(r.get("pr"), r.get("handin_id")): (r["points"], r["reason"]) for r in board["contributions"]}
        self.assertEqual(by_key[(None, sub3["id"])], (16, "leased"))
        self.assertEqual(by_key[(41, None)], (0, "surplus_cut"))
        self.assertEqual(by_key[(None, sub_late["id"])], (0, "already_composed"))

    def test_new_environment_archives_handin_composition_and_child_rejects_nested_reduce(self):
        tok_a = self._mint(test_ledger.ALICE)
        tok_b = self._mint(test_ledger.BOB)
        carol = {"id": 33, "login": "carol"}
        tok_c = self._mint(carol)

        l_a = self._take(test_ledger.ALICE, "L-fnd-1", mode="reduce")
        self._land_handin(
            tok_a, l_a["id"], "L-fnd-1", "reduce", _reduce_lean("L-fnd-1", slot=1), children=["N1", "N2"]
        )
        _, red1 = self._call("GET", "/desk/board?program=reduction")
        kids1 = {u["statement"]: u for u in red1["units"]}
        self.assertFalse(kids1["N1"]["reductions"])
        self.assertFalse(kids1["N2"]["reductions"])

        # Nested reduction on L-child-* is rejected cleanly (matches frozen.child reductions=False,
        # preventing uncomposable multi-depth deadlocks and desk_client validated_base_unit mismatches).
        self.now += 10
        with self.ledger.tx() as c:
            nested = self.ledger.next(c, test_ledger.BOB, self.now, unit=kids1["N1"]["id"], mode="reduce")
        self.assertIsNone(nested["gap"])
        self.assertIsNone(nested["lease"])

        l_n1_direct = self._take(test_ledger.BOB, kids1["N1"]["id"])
        st_bad_red, bad_red = self._call(
            "POST",
            "/desk/handin",
            {
                "lease": l_n1_direct["id"],
                "unit": kids1["N1"]["id"],
                "kind": "reduce",
                "content": _reduce_lean(kids1["N1"]["id"], slot=1),
            },
            token=tok_b,
        )
        self.assertEqual(st_bad_red, 400, bad_red)
        with self.ledger.tx() as c:
            self.ledger.update(c, test_ledger.BOB, self.now, l_n1_direct["id"], "no-time")

        for stmt in ("N1", "N2"):
            self.now += 10
            l_k = self._take(carol, kids1[stmt]["id"])
            self._land_handin(tok_c, l_k["id"], kids1[stmt]["id"], "check", _check_lean(kids1[stmt]["id"]))
        (plan_key,) = self._call("GET", "/desk/compositions")[1]
        _, plan = self._call("GET", f"/desk/compositions?plan={plan_key}")
        self._call("POST", "/desk/receipts", self._compose_cert(plan, "L-fnd-1"), hmac_key=RECEIPT_KEY)
        _, board_pre = self._call("GET", "/desk/leaderboard")
        self.assertIn("L-fnd-1", board_pre["compositions"])

        reopened = Ledger(self.db, CATALOG, test_ledger.REPO, environment="9" * 64)
        app2 = Application(reopened, "test-cid", RECEIPT_KEY, lambda: self.now, judge_key=JUDGE_KEY)
        resp = []
        board_post = json.loads(
            b"".join(app2({"REQUEST_METHOD": "GET", "PATH_INFO": "/desk/leaderboard", "QUERY_STRING": ""}, lambda s, h: resp.append(s))).decode()
        )
        self.assertEqual(board_post["compositions"], {})
        self.assertIn(plan_key, board_post["archived_compositions"])

    def test_reverse_landed_child_handins_agree_between_study_and_score(self):
        tok_a = self._mint(test_ledger.ALICE)
        tok_b = self._mint(test_ledger.BOB)
        carol = {"id": 33, "login": "carol"}
        tok_c = self._mint(carol)

        l_r = self._take(test_ledger.ALICE, "L-fnd-1", mode="reduce")
        sub_r, land_r = self._land_handin(
            tok_a, l_r["id"], "L-fnd-1", "reduce", _reduce_lean("L-fnd-1", slot=1), children=["RevA", "RevB"]
        )
        self.assertEqual((land_r["points"], land_r["reason"]), (0, "awaiting_composition"))
        with self.ledger.tx() as c:
            self.ledger.update(c, test_ledger.ALICE, self.now, l_r["id"], "reduced")
        _, red = self._call("GET", "/desk/board?program=reduction")
        kids = {u["statement"]: u for u in red["units"]}

        self.now += 10
        l_a = self._take(test_ledger.ALICE, kids["RevA"]["id"])
        sub_a = self._submit_and_accept(
            tok_a, l_a["id"], kids["RevA"]["id"], "check", _check_lean(kids["RevA"]["id"], tag="alice")
        )

        self.now += WINDOW + 20
        l_b = self._take(test_ledger.BOB, kids["RevA"]["id"])
        sub_b = self._submit_and_accept(
            tok_b, l_b["id"], kids["RevA"]["id"], "check", _check_lean(kids["RevA"]["id"], tag="bob")
        )

        self.now += 10
        self._land_accepted(sub_b, kids["RevA"]["id"], sha_tag="bob")

        self.now += 10
        self._land_accepted(sub_a, kids["RevA"]["id"], sha_tag="alice")

        self.now += 10
        l_c = self._take(carol, kids["RevB"]["id"])
        sub_c, _ = self._land_handin(tok_c, l_c["id"], kids["RevB"]["id"], "check", _check_lean(kids["RevB"]["id"]))

        (plan_key,) = self._call("GET", "/desk/compositions")[1]
        _, plan = self._call("GET", f"/desk/compositions?plan={plan_key}")
        input_paths = {item["path"] for item in plan["inputs"]}
        self.assertEqual(input_paths, {sub_r["path"], sub_a["path"], sub_c["path"]})
        self.assertNotEqual(sub_a["proof_sha256"], sub_b["proof_sha256"])
        reva_input = next(item for item in plan["inputs"] if item["unit"] == kids["RevA"]["id"])
        self.assertEqual(reva_input["sha256"], sub_a["proof_sha256"])
        self.assertEqual(reva_input["handin_id"], sub_a["id"])

        self._call("POST", "/desk/receipts", self._compose_cert(plan, "L-fnd-1"), hmac_key=RECEIPT_KEY)
        _, board = self._call("GET", "/desk/leaderboard")
        author_handin_ids = {a.get("handin_id") for a in board["compositions"]["L-fnd-1"]["authors"]}
        self.assertEqual(author_handin_ids, {sub_r["id"], sub_a["id"], sub_c["id"]})

        self.assertEqual(board["total_points"], 16 + 45 + 45)
        by_handin = {r.get("handin_id"): r for r in board["contributions"] if r.get("handin_id")}
        self.assertEqual((by_handin[sub_a["id"]]["points"], by_handin[sub_a["id"]]["reason"]), (45, "leased"))
        self.assertNotIn(sub_b["id"], by_handin)
        with self.ledger.tx() as c:
            row_b = c.execute("SELECT status, reason_code FROM handins WHERE id=?", (sub_b["id"],)).fetchone()
        self.assertEqual((row_b["status"], row_b["reason_code"]), ("landed", "surplus_handin"))


if __name__ == "__main__":
    unittest.main()
