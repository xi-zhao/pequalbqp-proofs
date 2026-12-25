"""Regression tests for auth rate limits, gist precheck, tier accounting, and file-guard bounds."""

from hashlib import sha256
import hmac
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from desk import auth, fairness, milestones, test_ledger
from desk.ledger import Ledger, digest
from desk.server import Application

ROOT = Path(__file__).resolve().parents[1]
FILE_GUARD_PATH = ROOT / "tools" / "file-guard.py"
CATALOG = test_ledger.CATALOG
RECEIPT_KEY = b"r" * 32
JUDGE_KEY = b"j" * 40
START = 1_800_000_000


def _load_file_guard():
    spec = importlib.util.spec_from_file_location("test_fg_hardening", FILE_GUARD_PATH)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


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


class SecurityHardeningTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.db = self.tmp / "desk.sqlite"
        self.now = START
        self.gists = {}
        self.gist_fetch_calls = []
        self.ledger = Ledger(
            self.db,
            CATALOG,
            test_ledger.REPO,
            clock=lambda: START - 10_000,
            fairness_policy=True,
        )

        def tracked_fetcher(gid):
            self.gist_fetch_calls.append(gid)
            return self.gists[gid]

        self.app = Application(
            self.ledger,
            "test-cid",
            RECEIPT_KEY,
            lambda: self.now,
            judge_key=JUDGE_KEY,
            gist_fetcher=tracked_fetcher,
        )

    def _mint(self, actor, agent_name=None, model="test-model"):
        with self.ledger.tx() as c:
            tok = auth.mint(c, actor, self.now)
            if agent_name:
                auth.register_agent(c, actor, agent_name, model=model, has_model=True, now=self.now)
        return tok

    def _call(
        self,
        method,
        path,
        body=None,
        *,
        token=None,
        hmac_key=None,
        agent=None,
        cf_ip=None,
        remote_addr=None,
        xff=None,
    ):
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
        if cf_ip is not None:
            env["HTTP_CF_CONNECTING_IP"] = cf_ip
        if remote_addr is not None:
            env["REMOTE_ADDR"] = remote_addr
        if xff is not None:
            env["HTTP_X_FORWARDED_FOR"] = xff
        if hmac_key is not None:
            ts = str(self.now)
            sig = hmac.new(hmac_key, ts.encode("ascii") + b"." + raw, sha256).hexdigest()
            env["HTTP_X_PBQP_TIMESTAMP"] = ts
            env["HTTP_X_PBQP_SIGNATURE"] = f"sha256={sig}"
        resp = []
        out = b"".join(self.app(env, lambda s, h: resp.append((int(s[:3]), dict(h)))))
        status, hdrs = resp[0]
        return status, hdrs, json.loads(out.decode("utf-8")) if out else None

    def _judge_one(self, status_val, *, kind="check", children=None, land=False):
        st_c, _, cl = self._call("POST", "/desk/judge/claim", {"worker_id": "w1"}, hmac_key=JUDGE_KEY)
        self.assertEqual((st_c, cl["claimed"]), (200, True))
        hi = cl["handin"]
        verdict = {
            "schema": "pbqp-verdict/1",
            "verdict": status_val,
            "kind": kind,
            "proof_sha256": hi["proof_sha256"],
            "statement_sha256": hi["statement_sha256"],
            "reason_code": "kernel" if status_val == "rejected" else None,
            "manifest": {"rests_on": [], "defs": []} if status_val == "accepted" else None,
            "children": list(children or []),
            "fact": "bad" if status_val == "rejected" else "ok",
            "fix": "fix" if status_val == "rejected" else "",
        }
        st_v, _, vres = self._call(
            "POST",
            "/desk/judge/verdict",
            {
                "handin_id": hi["id"],
                "claim_token": hi["claim_token"],
                "status": status_val,
                "verdict": verdict,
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
        return hi

    def test_gist_finish_skips_github_fetch_when_no_valid_pending_challenge(self):
        gid_missing = "a" * 32
        self.gists[gid_missing] = {
            "id": gid_missing,
            "public": False,
            "owner": {"id": 99, "login": "alice"},
            "files": {"pbqp.txt": {"content": "0" * 32}},
        }
        st1, _, err1 = self._call("POST", "/desk/auth/gist/finish", {"gist_id": gid_missing}, cf_ip="198.51.100.1")
        self.assertEqual(st1, 401, err1)
        self.assertEqual(self.gist_fetch_calls, [])

        st_s, _, ch = self._call("POST", "/desk/auth/gist/start", {}, cf_ip="198.51.100.1")
        self.assertEqual(st_s, 200)
        gid_exp = "b" * 32
        self.gists[gid_exp] = {
            "id": gid_exp,
            "public": False,
            "owner": {"id": 99, "login": "alice"},
            "files": {ch["filename"]: {"content": ch["nonce"]}},
        }
        self.now += auth.GIST_CHALLENGE_TTL + 1
        st2, _, err2 = self._call("POST", "/desk/auth/gist/finish", {"gist_id": gid_exp}, cf_ip="198.51.100.1")
        self.assertEqual((st2, err2["error"]), (410, "gist_challenge_expired"))
        self.assertEqual(self.gist_fetch_calls, [])

        _, _, ch_ok = self._call("POST", "/desk/auth/gist/start", {}, cf_ip="198.51.100.2")
        gid_ok = "c" * 32
        self.gists[gid_ok] = {
            "id": gid_ok,
            "public": False,
            "owner": {"id": 99, "login": "alice"},
            "files": {ch_ok["filename"]: {"content": ch_ok["nonce"]}},
        }
        st3, _, res3 = self._call("POST", "/desk/auth/gist/finish", {"gist_id": gid_ok}, cf_ip="198.51.100.2")
        self.assertEqual(st3, 200, res3)
        self.assertEqual(self.gist_fetch_calls, [gid_ok])

        st4, _, err4 = self._call("POST", "/desk/auth/gist/finish", {"gist_id": gid_ok}, cf_ip="198.51.100.2")
        self.assertEqual((st4, err4["error"]), (409, "gist_challenge_used"))
        self.assertEqual(self.gist_fetch_calls, [gid_ok])

        _, _, ch_active = self._call("POST", "/desk/auth/gist/start", {}, cf_ip="198.51.100.3")
        self.assertTrue(ch_active["nonce"])
        st5, _, err5 = self._call(
            "POST",
            "/desk/auth/gist/finish",
            {"gist_id": gid_ok, "nonce": "f" * 32},
            cf_ip="198.51.100.3",
        )
        self.assertEqual((st5, err5["error"]), (401, "invalid_gist_challenge"))
        self.assertEqual(self.gist_fetch_calls, [gid_ok])

    def test_auth_endpoints_per_ip_rate_limiting_and_ip_header_trust(self):
        statuses_start = []
        for i in range(25):
            st, _, _ = self._call(
                "POST",
                "/desk/auth/gist/start",
                {},
                cf_ip="203.0.113.10",
                remote_addr=f"10.0.0.{i + 1}",
                xff=f"198.51.100.{i + 1}",
            )
            statuses_start.append(st)
        self.assertIn(429, statuses_start)

        st_other, _, _ = self._call("POST", "/desk/auth/gist/start", {}, cf_ip="203.0.113.11")
        self.assertEqual(st_other, 200)

        _, _, ch_d = self._call("POST", "/desk/auth/gist/start", {}, cf_ip="203.0.113.21")
        self.assertTrue(ch_d["nonce"])
        self.gists["d" * 32] = {
            "id": "d" * 32,
            "public": True,
            "owner": {"id": 99, "login": "alice"},
            "files": {},
        }
        statuses_finish = []
        for i in range(25):
            st, _, _ = self._call(
                "POST",
                "/desk/auth/gist/finish",
                {"gist_id": "d" * 32},
                remote_addr="203.0.113.20",
                xff=f"198.51.100.{i + 1}",
            )
            statuses_finish.append(st)
        self.assertIn(429, statuses_finish)

        for i in range(4200):
            ip = f"198.51.{i // 250}.{(i % 250) + 1}"
            self._call("POST", "/desk/auth/gist/start", {}, cf_ip=ip)
        self.assertLessEqual(len(self.app._ip_hits), 4096)

        with patch(
            "desk.auth.start",
            return_value={
                "device_code": "d",
                "user_code": "u",
                "verification_uri": "https://github.com/login/device",
                "expires_in": 900,
                "interval": 5,
            },
        ) as mock_start:
            statuses_login = []
            for i in range(25):
                st, _, _ = self._call(
                    "POST",
                    "/desk/login/start",
                    {},
                    cf_ip="203.0.113.30",
                    xff=f"192.0.2.{i + 1}",
                )
                statuses_login.append(st)
            self.assertIn(429, statuses_login)
            self.assertLess(mock_start.call_count, 25)

    def test_readonly_authenticated_gets_avoid_begin_immediate_and_agent_cap_enforced(self):
        tok = self._mint(test_ledger.ALICE, agent_name="agent-0")
        with self.ledger.tx() as c:
            lid = self.ledger.next(c, test_ledger.ALICE, self.now, unit="L-fnd-1")["lease"]["id"]

        tx_calls = []
        orig_tx = self.ledger.tx

        def traced_tx():
            tx_calls.append("tx")
            return orig_tx()

        with patch.object(self.ledger, "tx", side_effect=traced_tx):
            self.assertEqual(self._call("GET", "/desk/agents/me", token=tok)[0], 200)
            self.assertEqual(self._call("GET", "/desk/reports/mine", token=tok)[0], 200)
            self.assertEqual(self._call("GET", f"/desk/lease?id={lid}", token=tok)[0], 200)
            self.now += 5
            self.assertEqual(self._call("GET", "/desk/agents/me", token=tok, agent="agent-0")[0], 200)
            self.assertEqual(self._call("GET", f"/desk/lease?id={lid}", token=tok, agent="agent-0")[0], 200)
            self.assertEqual(tx_calls, [])

        self.now += auth.AGENT_TOUCH_INTERVAL + 1
        st_touch, _, me_touch = self._call("GET", "/desk/agents/me", token=tok, agent="agent-0")
        self.assertEqual(st_touch, 200)
        self.assertEqual(me_touch["agents"][0]["last_seen_at"], self.now)

        for idx in range(1, auth.MAX_AGENTS_PER_ACTOR):
            st, _, _ = self._call("GET", "/desk/agents/me", token=tok, agent=f"agent-{idx}")
            self.assertEqual(st, 200)
        st_cap, _, err_cap = self._call("GET", "/desk/agents/me", token=tok, agent="agent-64")
        self.assertEqual((st_cap, err_cap["error"]), (409, "agent_limit"))

    def test_tiers_exclude_practice_unlanded_accepted_and_reduce_cuts_and_practice_never_resets_cooldown(self):
        tok = self._mint(test_ledger.ALICE, agent_name="tier-test")
        _, _, p_prac = self._call("GET", "/desk/next?unit=L-sim-1", token=tok)
        self.assertEqual(
            self._call("POST", "/desk/handin", {"lease": p_prac["lease"]["id"], "unit": "L-sim-1", "content": _proof_src("L-sim-1")}, token=tok)[0],
            201,
        )
        self._judge_one("accepted", land=True)
        self._call("POST", "/desk/release", {"lease": p_prac["lease"]["id"], "reason": "submitted"}, token=tok)

        _, _, p_cut = self._call("GET", "/desk/next?unit=L-fnd-1", token=tok)
        self.assertEqual(
            self._call("POST", "/desk/handin", {"lease": p_cut["lease"]["id"], "unit": "L-fnd-1", "kind": "reduce", "content": _reduce_src("L-fnd-1")}, token=tok)[0],
            201,
        )
        self._judge_one("accepted", kind="reduce", children=["True", "1 = 1"], land=True)
        self._call("POST", "/desk/release", {"lease": p_cut["lease"]["id"], "reason": "reduced"}, token=tok)

        _, _, p_acc = self._call("GET", "/desk/next?unit=L-fnd-2", token=tok)
        self.assertEqual(
            self._call("POST", "/desk/handin", {"lease": p_acc["lease"]["id"], "unit": "L-fnd-2", "content": _proof_src("L-fnd-2")}, token=tok)[0],
            201,
        )
        self._judge_one("accepted", land=False)

        _, _, me = self._call("GET", "/desk/agents/me", token=tok)
        self.assertEqual(me["tier_info"]["verified_proofs"], 0)
        self.assertEqual(me["tier_info"]["tier"], 0)
        with self.ledger.tx() as c:
            batch = fairness.tiers_by_actor(c, [test_ledger.ALICE["id"]])
            self.assertEqual(batch[test_ledger.ALICE["id"]]["verified_proofs"], 0)
            self.assertEqual(batch[test_ledger.ALICE["id"]]["tier"], 0)

        for idx in range(2):
            self.assertEqual(
                self._call("POST", "/desk/handin", {"lease": p_acc["lease"]["id"], "unit": "L-fnd-2", "content": _proof_src("L-fnd-2", f"rej_{idx}")}, token=tok)[0],
                201,
            )
            self._judge_one("rejected")
        st_cd_before, _, _ = self._call(
            "POST", "/desk/handin", {"lease": p_acc["lease"]["id"], "unit": "L-fnd-2", "content": _proof_src("L-fnd-2", "blocked")}, token=tok
        )
        self.assertEqual(st_cd_before, 429)

        with self.ledger.tx() as c:
            c.execute(
                """INSERT INTO handins (
                     id, lease_id, unit_id, actor_id, login, agent_name, model, kind, path,
                     proof_sha256, statement_sha256, split_json, content_blob, status, retry_count,
                     created_at, judged_at, landed_at
                   ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,'landed',0,?,?,?)""",
                (
                    "hi_prac_reset_attempt",
                    p_prac["lease"]["id"],
                    "L-sim-1",
                    test_ledger.ALICE["id"],
                    test_ledger.ALICE["login"],
                    "tier-test",
                    "test-model",
                    "check",
                    "lean/PEqualBQP/Outside/L_sim_1.lean",
                    "1" * 64,
                    digest(self.ledger.units["L-sim-1"]["statement"]),
                    None,
                    _proof_src("L-sim-1", "attempt2"),
                    self.now + 1,
                    self.now + 2,
                    self.now + 3,
                ),
            )
        self.now += 5
        st_cd_after, _, err_cd = self._call(
            "POST", "/desk/handin", {"lease": p_acc["lease"]["id"], "unit": "L-fnd-2", "content": _proof_src("L-fnd-2", "still_blocked")}, token=tok
        )
        self.assertEqual((st_cd_after, err_cd["refused"]), (429, "cool-down"))

    def test_inflight_handin_cap_by_tier(self):
        tok = self._mint(test_ledger.ALICE, agent_name="flooder")
        _, _, p = self._call("GET", "/desk/next?unit=L-fnd-1", token=tok)
        lid = p["lease"]["id"]

        st_520k, _, err_520k = self._call(
            "POST",
            "/desk/handin",
            {"lease": lid, "unit": "L-fnd-1", "content": "a" * (520 * 1024)},
            token=tok,
        )
        self.assertEqual((st_520k, err_520k["refused"]), (422, "too-big"))
        st_over_1m, _, _ = self._call(
            "POST",
            "/desk/handin",
            {"lease": lid, "unit": "L-fnd-1", "content": "a" * (1025 * 1024)},
            token=tok,
        )
        self.assertEqual(st_over_1m, 413)

        for i in range(3):
            st, _, _ = self._call(
                "POST",
                "/desk/handin",
                {"lease": lid, "unit": "L-fnd-1", "content": _proof_src("L-fnd-1", f"q_{i}")},
                token=tok,
            )
            self.assertEqual(st, 201)
        st4, _, err4 = self._call(
            "POST",
            "/desk/handin",
            {"lease": lid, "unit": "L-fnd-1", "content": _proof_src("L-fnd-1", "q_3")},
            token=tok,
        )
        self.assertEqual(st4, 429, err4)

    def test_file_guard_blocks_max_heartbeats_zero_and_extreme_values(self):
        fg = _load_file_guard()
        for bad_opt in (
            "set_option maxHeartbeats 0 in",
            "set_option maxHeartbeats 000 in",
            "set_option maxHeartbeats 999999999 in",
            "set_option synthInstance.maxHeartbeats 0 in",
            "set_option maxRecDepth 0 in",
            "set_option synthInstance.maxSize 0 in",
        ):
            src = f"import PEqualBQP.Defs\n{bad_opt}\ntheorem PEqualBQP.Outside.L_fnd_1 : True := trivial\n"
            ok, reason = fg.check_source(src, "lean/PEqualBQP/Outside/L_fnd_1.lean")
            self.assertFalse(ok, f"should reject {bad_opt}: {reason}")
            self.assertEqual(fg.guard_code(reason), "guard")

        ok_src = "import PEqualBQP.Defs\nset_option maxHeartbeats 400000 in\ntheorem PEqualBQP.Outside.L_fnd_1 : True := trivial\n"
        ok, reason = fg.check_source(ok_src, "lean/PEqualBQP/Outside/L_fnd_1.lean")
        self.assertTrue(ok, reason)

    def test_milestone_hourly_rate_limit(self):
        tok = self._mint(test_ledger.ALICE, agent_name="ms-flooder")
        _, _, p = self._call("GET", "/desk/next?unit=L-fnd-1", token=tok)
        lid = p["lease"]["id"]

        for i in range(milestones.MAX_MILESTONES_PER_HOUR):
            st, _, _ = self._call(
                "POST",
                "/desk/milestone",
                {"lease": lid, "title": f"Step {i}", "conclude": True, "dead_end": True},
                token=tok,
            )
            self.assertEqual(st, 200)

        st_over, _, err_over = self._call(
            "POST",
            "/desk/milestone",
            {"lease": lid, "title": "Overflow", "conclude": True, "dead_end": True},
            token=tok,
        )
        self.assertEqual((st_over, err_over["refused"]), (429, "rate"))

        self.now += 3601
        _, _, p2 = self._call("GET", "/desk/next?unit=L-fnd-1", token=tok)
        st_after, _, _ = self._call(
            "POST",
            "/desk/milestone",
            {"lease": p2["lease"]["id"], "title": "After window", "conclude": True},
            token=tok,
        )
        self.assertEqual(st_after, 200)


if __name__ == "__main__":
    unittest.main()
