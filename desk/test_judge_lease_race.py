"""Focused regression tests for P0-3 (judge lease & reclaim loop), P1-3 (accepted race), and P2 hand-in defenses."""

import base64
from hashlib import sha256
import hmac
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import textwrap
import threading
import time
import unittest
from unittest.mock import patch
from wsgiref.simple_server import WSGIRequestHandler, make_server

from desk import auth, handins, test_ledger
from desk.ledger import Ledger, WINDOW
from desk.server import Application

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW_PATH = ROOT / ".github" / "workflows" / "judge-handin.yml"
WORKER_PATH = ROOT / ".github" / "scripts" / "judge_worker.py"
CATALOG = test_ledger.CATALOG
RECEIPT_KEY = b"r" * 32
JUDGE_KEY = b"j" * 40
START = 1_800_000_000

PROOF_A = (
    "import PEqualBQP.Defs\n\n"
    "theorem PEqualBQP.Outside.L_fnd_1 : True := trivial\n"
)

PROOF_B = (
    "import PEqualBQP.Defs\n\n"
    "namespace PEqualBQP.Outside.L_fnd_1\n\n"
    "private lemma alt_ok : True := trivial\n\n"
    "end PEqualBQP.Outside.L_fnd_1\n\n"
    "theorem PEqualBQP.Outside.L_fnd_1 : True := PEqualBQP.Outside.L_fnd_1.alt_ok\n"
)

REDUCE_3_KIDS = (
    "import PEqualBQP.Defs\n\n"
    "theorem PEqualBQP.Outside.R_fnd_1_1 : True → 1 = 1 → 2 = 2 → True := by\n"
    "  intro h _ _\n"
    "  exact h\n"
)

REDUCE_4_KIDS = (
    "import PEqualBQP.Defs\n\n"
    "theorem PEqualBQP.Outside.R_fnd_2_1 : True → 1 = 1 → 2 = 2 → 3 = 3 → True := by\n"
    "  intro h _ _ _\n"
    "  exact h\n"
)


class _QuietHandler(WSGIRequestHandler):
    def log_message(self, *args):
        pass


def _load_worker_mod():
    spec = importlib.util.spec_from_file_location("pbqp_judge_worker_race_test", WORKER_PATH)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _make_verdict(
    proof_sha256,
    statement_sha256,
    *,
    verdict="accepted",
    kind="check",
    reason_code=None,
    children=None,
    fact="ok",
    fix="",
):
    kids = list(children or [])
    manifest = (
        {"rests_on": [{"module": "PEqualBQP.Outside.L_fnd_1", "sha256": proof_sha256}], "defs": []}
        if verdict == "accepted"
        else None
    )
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


class JudgeLeaseAndRaceTests(unittest.TestCase):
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
            clock=lambda: START - 10_000,
            fairness_policy=True,
        )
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

    def _take(self, actor, uid, *, another=False):
        with self.ledger.tx() as c:
            return self.ledger.next(c, actor, self.now, unit=uid, model="test-model", another=another)["lease"]

    def _call(self, method, path, body=None, *, token=None, judge=False):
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
        if judge:
            ts = str(self.now)
            sig = hmac.new(JUDGE_KEY, ts.encode("ascii") + b"." + raw, sha256).hexdigest()
            env["HTTP_X_PBQP_TIMESTAMP"] = ts
            env["HTTP_X_PBQP_SIGNATURE"] = f"sha256={sig}"
        resp = []
        out = b"".join(self.app(env, lambda s, h: resp.append(int(s[:3]))))
        return resp[0], json.loads(out.decode("utf-8")) if out else None

    def test_workflow_serializes_cron_passes_4200s_lease_and_guards_mutable_image(self):
        wf = WORKFLOW_PATH.read_text(encoding="utf-8")
        top = wf.split("\njobs:\n", 1)[0]
        self.assertRegex(
            top,
            r"(?ms)^concurrency:\n\s+group:\s*judge-handin\n\s+cancel-in-progress:\s*false\b",
        )
        self.assertIn("--lease-s 4800", wf)
        self.assertNotIn("|| 'ghcr.io/xi-zhao/pequalbqp-checker:latest'", wf)

        step_block = wf.split("- name: Require pinned OCI checker image\n", 1)[1].split("\n      - name:", 1)[0]
        script = textwrap.dedent(step_block.split("run: |\n", 1)[1])

        env_file = self.tmp / "github_env"
        base_env = {"PATH": os.environ.get("PATH", ""), "GITHUB_ENV": str(env_file)}

        p_unset = subprocess.run(["bash", "-c", script], env=base_env, capture_output=True, text=True)
        self.assertNotEqual(p_unset.returncode, 0)

        p_latest = subprocess.run(
            ["bash", "-c", script],
            env={**base_env, "PBQP_CHECKER_IMAGE": "ghcr.io/xi-zhao/pequalbqp-checker:latest"},
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(p_latest.returncode, 0)

        p_untagged = subprocess.run(
            ["bash", "-c", script],
            env={**base_env, "PBQP_CHECKER_IMAGE": "ghcr.io/xi-zhao/pequalbqp-checker"},
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(p_untagged.returncode, 0)

        p_allowed = subprocess.run(
            ["bash", "-c", script],
            env={
                **base_env,
                "PBQP_CHECKER_IMAGE": "ghcr.io/xi-zhao/pequalbqp-checker:latest",
                "PBQP_ALLOW_MUTABLE_CHECKER_IMAGE": "true",
            },
            capture_output=True,
            text=True,
        )
        self.assertEqual(p_allowed.returncode, 0, p_allowed.stderr)
        self.assertIn("::warning::", p_allowed.stdout)

        p_unset_allowed = subprocess.run(
            ["bash", "-c", script],
            env={**base_env, "PBQP_ALLOW_MUTABLE_CHECKER_IMAGE": "true"},
            capture_output=True,
            text=True,
        )
        self.assertEqual(p_unset_allowed.returncode, 0, p_unset_allowed.stderr)
        self.assertIn("::warning::", p_unset_allowed.stdout)
        self.assertIn("PBQP_CHECKER_IMAGE=ghcr.io/xi-zhao/pequalbqp-checker:latest", env_file.read_text(encoding="utf-8"))

        p_pinned = subprocess.run(
            ["bash", "-c", script],
            env={**base_env, "PBQP_CHECKER_IMAGE": "ghcr.io/xi-zhao/pequalbqp-checker@sha256:" + ("a" * 64)},
            capture_output=True,
            text=True,
        )
        self.assertEqual(p_pinned.returncode, 0, p_pinned.stderr)
        self.assertNotIn("::warning::", p_pinned.stdout)

    def test_worker_default_lease_and_server_accepts_4200s(self):
        worker = _load_worker_mod()
        args = worker.build_parser().parse_args(["claim", "--out-dir", str(self.tmp / "out")])
        self.assertGreaterEqual(args.lease_s, 4200)

        tok = self._mint(test_ledger.ALICE)
        lease = self._take(test_ledger.ALICE, "L-fnd-1")
        st, sub = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease["id"], "unit": "L-fnd-1", "content": PROOF_A},
            token=tok,
        )
        self.assertEqual(st, 201, sub)

        st_c, claimed = self._call(
            "POST",
            "/desk/judge/claim",
            {"worker_id": "w-reduce", "lease_s": 4200},
            judge=True,
        )
        self.assertEqual(st_c, 200)
        self.assertTrue(claimed["claimed"])
        self.assertEqual(claimed["handin"]["claim_expires_at"], self.now + 4200)

        # Verify judge_worker.py claim CLI default (--lease-s omitted) sends >= 4200 over HTTP
        lease2 = self._take(test_ledger.BOB, "L-fnd-2")
        tok_b = self._mint(test_ledger.BOB)
        st2, _ = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease2["id"], "unit": "L-fnd-2", "content": "import PEqualBQP.Defs\ntheorem PEqualBQP.Outside.L_fnd_2 : True := trivial\n"},
            token=tok_b,
        )
        self.assertEqual(st2, 201)
        self.now = int(time.time())
        with make_server("127.0.0.1", 0, self.app, handler_class=_QuietHandler) as srv:
            th = threading.Thread(target=srv.serve_forever, daemon=True)
            th.start()
            try:
                out_dir = self.tmp / "cli_claim"
                wenv = {
                    **os.environ,
                    "PBQP_DESK_URL": f"http://127.0.0.1:{srv.server_port}/desk",
                    "PBQP_JUDGE_KEY": JUDGE_KEY.decode("utf-8"),
                }
                proc = subprocess.run(
                    [sys.executable, "-I", str(WORKER_PATH), "claim", "--out-dir", str(out_dir)],
                    capture_output=True,
                    text=True,
                    env=wenv,
                    check=True,
                )
            finally:
                srv.shutdown()
                th.join()
        cli_claimed = json.loads(proc.stdout)
        self.assertTrue(cli_claimed["claimed"])
        self.assertGreaterEqual(cli_claimed["handin"]["claim_expires_at"], self.now + 4200 - 5)

    def test_expired_lease_reclaim_increments_retry_count_and_stops_at_max_fault_retries(self):
        tok = self._mint(test_ledger.ALICE)
        lease = self._take(test_ledger.ALICE, "L-fnd-1")
        st, sub = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease["id"], "unit": "L-fnd-1", "content": PROOF_A},
            token=tok,
        )
        self.assertEqual(st, 201)
        hid = sub["id"]

        # Attempt 1 (retry_count=0) expires after 60s
        _, c1 = self._call("POST", "/desk/judge/claim", {"worker_id": "w1", "lease_s": 60}, judge=True)
        self.assertTrue(c1["claimed"])
        self.now += 60

        # Reclaim #1 -> retry_count=1, attempt 2 claimed and expires
        _, c2 = self._call("POST", "/desk/judge/claim", {"worker_id": "w2", "lease_s": 60}, judge=True)
        self.assertTrue(c2["claimed"])
        self.assertEqual(c2["handin"]["id"], hid)
        with self.ledger.tx() as c:
            self.assertEqual(c.execute("SELECT retry_count FROM handins WHERE id=?", (hid,)).fetchone()[0], 1)
        self.now += 60

        # Reclaim #2 -> retry_count=2, attempt 3 claimed and expires
        _, c3 = self._call("POST", "/desk/judge/claim", {"worker_id": "w3", "lease_s": 60}, judge=True)
        self.assertTrue(c3["claimed"])
        self.assertEqual(c3["handin"]["id"], hid)
        with self.ledger.tx() as c:
            self.assertEqual(c.execute("SELECT retry_count FROM handins WHERE id=?", (hid,)).fetchone()[0], 2)
        self.now += 60

        # Next claim sees retry_count >= MAX_FAULT_RETRIES -> terminal fault, never loops again
        _, c4 = self._call("POST", "/desk/judge/claim", {"worker_id": "w4", "lease_s": 60}, judge=True)
        self.assertEqual(c4, {"claimed": False})
        with self.ledger.tx() as c:
            row = c.execute("SELECT status, retry_count, reason_code, claim_token FROM handins WHERE id=?", (hid,)).fetchone()
            self.assertEqual(row["status"], "fault")
            self.assertEqual(row["retry_count"], handins.MAX_FAULT_RETRIES)
            self.assertEqual(row["reason_code"], "claim_lease_expired")
            self.assertIsNone(row["claim_token"])

        # Mixed path: 1 explicit fault verdict (retry_count=1) + 1 expiry reclaim (retry_count=2) + 1 expiry -> terminal fault
        lease2 = self._take(test_ledger.BOB, "L-fnd-2")
        tok_b = self._mint(test_ledger.BOB)
        st_b, sub_b = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease2["id"], "unit": "L-fnd-2", "content": "import PEqualBQP.Defs\ntheorem PEqualBQP.Outside.L_fnd_2 : True := trivial\n"},
            token=tok_b,
        )
        self.assertEqual(st_b, 201)
        hid_b = sub_b["id"]
        _, m1 = self._call("POST", "/desk/judge/claim", {"worker_id": "w1", "lease_s": 60}, judge=True)
        vf = _make_verdict(m1["handin"]["proof_sha256"], m1["handin"]["statement_sha256"], verdict="fault", fact="oom", fix="retry")
        st_vf, r_vf = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": hid_b, "claim_token": m1["handin"]["claim_token"], "status": "fault", "verdict": vf},
            judge=True,
        )
        self.assertEqual((st_vf, r_vf["status"], r_vf["retry_count"]), (200, "queued", 1))
        _, m2 = self._call("POST", "/desk/judge/claim", {"worker_id": "w2", "lease_s": 60}, judge=True)
        self.assertTrue(m2["claimed"])
        self.now += 60
        _, m3 = self._call("POST", "/desk/judge/claim", {"worker_id": "w3", "lease_s": 60}, judge=True)
        self.assertTrue(m3["claimed"])
        self.now += 60
        _, m4 = self._call("POST", "/desk/judge/claim", {"worker_id": "w4", "lease_s": 60}, judge=True)
        self.assertEqual(m4, {"claimed": False})
        with self.ledger.tx() as c:
            row_b = c.execute("SELECT status, retry_count, reason_code FROM handins WHERE id=?", (hid_b,)).fetchone()
            self.assertEqual((row_b["status"], row_b["retry_count"], row_b["reason_code"]), ("fault", 2, "claim_lease_expired"))

    def test_competing_accepted_handin_settles_rejected_on_path_already_exists(self):
        tok_a = self._mint(test_ledger.ALICE)
        tok_b = self._mint(test_ledger.BOB)
        la = self._take(test_ledger.ALICE, "L-fnd-1")
        st1, h1 = self._call(
            "POST",
            "/desk/handin",
            {"lease": la["id"], "unit": "L-fnd-1", "content": PROOF_A},
            token=tok_a,
        )
        self.assertEqual(st1, 201)

        self.now += WINDOW + 10
        lb = self._take(test_ledger.BOB, "L-fnd-1")
        st2, h2 = self._call(
            "POST",
            "/desk/handin",
            {"lease": lb["id"], "unit": "L-fnd-1", "content": PROOF_B},
            token=tok_b,
        )
        self.assertEqual(st2, 201)

        # Claim and accept both H1 and H2
        _, c1 = self._call("POST", "/desk/judge/claim", {"worker_id": "w1"}, judge=True)
        _, c2 = self._call("POST", "/desk/judge/claim", {"worker_id": "w2"}, judge=True)
        for cl in (c1, c2):
            hi = cl["handin"]
            v = _make_verdict(hi["proof_sha256"], hi["statement_sha256"], verdict="accepted")
            st_v, _ = self._call(
                "POST",
                "/desk/judge/verdict",
                {"handin_id": hi["id"], "claim_token": hi["claim_token"], "status": "accepted", "verdict": v},
                judge=True,
            )
            self.assertEqual(st_v, 200)

        # H1 lands on main first
        st_l1, r_l1 = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": h1["id"], "status": "landed", "landed_commit_sha": "a" * 40, "landed_at": self.now + 5},
            judge=True,
        )
        self.assertEqual(st_l1, 200)
        self.assertEqual(r_l1["status"], "landed")

        # Now H2 runs judge_worker.py land and sees PROOF_A (different bytes) already on main
        worker = _load_worker_mod()
        work = self.tmp / "land_race"
        work.mkdir()
        proof_p = work / "proof.lean"
        meta_p = work / "handin.json"
        verdict_p = work / "verdict.json"
        proof_p.write_text(PROOF_B, encoding="utf-8")
        hi2 = c2["handin"]
        meta_p.write_text(json.dumps({k: v for k, v in hi2.items() if k != "content_blob"}), encoding="utf-8")
        verdict_p.write_text(
            json.dumps(_make_verdict(hi2["proof_sha256"], hi2["statement_sha256"], verdict="accepted")),
            encoding="utf-8",
        )

        gh_methods = []

        def fake_gh_existing(token, path, *, method="GET", body=None):
            gh_methods.append(method)
            return 200, {"content": base64.b64encode(PROOF_A.encode("utf-8")).decode("ascii")}

        self.now = int(time.time())
        with make_server("127.0.0.1", 0, self.app, handler_class=_QuietHandler) as srv:
            th = threading.Thread(target=srv.serve_forever, daemon=True)
            th.start()
            try:
                env_base = {
                    "GH_TOKEN": "ghs_token_1234567890",
                    "GITHUB_REPOSITORY": test_ledger.REPO,
                    "PBQP_DESK_URL": f"http://127.0.0.1:{srv.server_port}/desk",
                    "PBQP_JUDGE_KEY": JUDGE_KEY.decode("utf-8"),
                }
                with (
                    patch.dict(os.environ, env_base, clear=False),
                    patch.object(worker, "_github_api_call", side_effect=fake_gh_existing),
                ):
                    rc = worker.main(
                        [
                            "land",
                            "--handin-json",
                            str(meta_p),
                            "--proof-file",
                            str(proof_p),
                            "--verdict-file",
                            str(verdict_p),
                            "--branch",
                            "main",
                        ]
                    )
                with (
                    patch.dict(os.environ, env_base, clear=False),
                    patch.object(worker, "_github_api_call", side_effect=fake_gh_existing),
                ):
                    # Second idempotent run must also converge cleanly with 0
                    rc2 = worker.main(
                        [
                            "land",
                            "--handin-json",
                            str(meta_p),
                            "--proof-file",
                            str(proof_p),
                            "--verdict-file",
                            str(verdict_p),
                            "--branch",
                            "main",
                        ]
                    )
            finally:
                srv.shutdown()
                th.join()

        self.assertEqual(rc, 0)
        self.assertEqual(rc2, 0)
        self.assertEqual(gh_methods, ["GET", "GET"])

        _, pub = self._call("GET", "/desk/handins")
        self.assertEqual(pub["counts"]["accepted"], 0)
        self.assertEqual(pub["counts"]["landed"], 1)
        self.assertEqual(pub["counts"]["rejected"], 1)
        with self.ledger.tx() as c:
            row2 = c.execute("SELECT status, reason_code FROM handins WHERE id=?", (h2["id"],)).fetchone()
            self.assertEqual((row2["status"], row2["reason_code"]), ("rejected", "path_already_exists"))

        # Rejected H2 cannot subsequently transition to landed
        st_bad_land, _ = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": h2["id"], "status": "landed", "landed_commit_sha": "b" * 40},
            judge=True,
        )
        self.assertEqual(st_bad_land, 409)

        # Direct API accepted -> rejected with top-level reason='superseded_before_land' (no verdict doc) is also idempotent
        self.now += WINDOW + 10
        lc = self._take(test_ledger.ALICE, "L-fnd-2")
        _, h3 = self._call(
            "POST",
            "/desk/handin",
            {"lease": lc["id"], "unit": "L-fnd-2", "content": "import PEqualBQP.Defs\ntheorem PEqualBQP.Outside.L_fnd_2 : True := trivial\n"},
            token=tok_a,
        )
        _, c3 = self._call("POST", "/desk/judge/claim", {"worker_id": "w3"}, judge=True)
        hi3 = c3["handin"]
        v3 = _make_verdict(hi3["proof_sha256"], hi3["statement_sha256"], verdict="accepted")
        self.assertEqual(
            self._call(
                "POST",
                "/desk/judge/verdict",
                {"handin_id": h3["id"], "claim_token": hi3["claim_token"], "status": "accepted", "verdict": v3},
                judge=True,
            )[0],
            200,
        )
        st_sup, r_sup = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": h3["id"], "status": "rejected", "reason": "superseded_before_land"},
            judge=True,
        )
        self.assertEqual((st_sup, r_sup["status"], r_sup["reason_code"]), (200, "rejected", "superseded_before_land"))
        st_sup_replay, r_sup_replay = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": h3["id"], "status": "rejected", "reason": "superseded_before_land"},
            judge=True,
        )
        self.assertEqual((st_sup_replay, r_sup_replay["idempotent"]), (200, True))
        self.assertEqual(
            self._call(
                "POST",
                "/desk/judge/verdict",
                {"handin_id": h3["id"], "status": "rejected", "reason": "other_reason"},
                judge=True,
            )[0],
            409,
        )

    def test_verdict_requires_claim_token_on_judging_and_enforces_tier_split_fanout(self):
        tok = self._mint(test_ledger.ALICE)
        lease = self._take(test_ledger.ALICE, "L-fnd-1")
        st, sub = self._call(
            "POST",
            "/desk/handin",
            {"lease": lease["id"], "unit": "L-fnd-1", "kind": "reduce", "content": REDUCE_3_KIDS},
            token=tok,
        )
        self.assertEqual(st, 201, sub)

        _, c1 = self._call("POST", "/desk/judge/claim", {"worker_id": "w1"}, judge=True)
        hi = c1["handin"]
        v3 = _make_verdict(
            hi["proof_sha256"],
            hi["statement_sha256"],
            verdict="accepted",
            kind="reduce",
            children=["True", "1 = 1", "2 = 2"],
        )

        # Missing claim_token on judging row must be rejected with 409
        for status_val in ("accepted", "rejected", "fault"):
            v_try = _make_verdict(
                hi["proof_sha256"],
                hi["statement_sha256"],
                verdict=status_val,
                kind="reduce",
                children=["True", "1 = 1"] if status_val == "accepted" else None,
            )
            st_no_tok, err_no_tok = self._call(
                "POST",
                "/desk/judge/verdict",
                {"handin_id": hi["id"], "status": status_val, "verdict": v_try},
                judge=True,
            )
            self.assertEqual((st_no_tok, err_no_tok["reason_code"]), (409, "claim_mismatch"))

        # Tier 0 actor omitted split_json at submit -> verdict() must transition to terminal rejected (over_fanout)
        # instead of returning HTTP 400 and looping on timeouts!
        st_fan3, res_fan3 = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": hi["id"], "claim_token": hi["claim_token"], "status": "accepted", "verdict": v3},
            judge=True,
        )
        self.assertEqual(st_fan3, 200, res_fan3)
        self.assertEqual((res_fan3["status"], res_fan3["reason_code"]), ("rejected", "over_fanout"))
        self.assertIn("Tier 0", res_fan3["fact"])
        self.assertTrue(res_fan3["fix"])

        # Release L-fnd-1 lease slot, then unlock Tier 1 on L-fnd-4
        self._call("POST", "/desk/release", {"lease": lease["id"], "reason": "no-time"}, token=tok)
        l_win = self._take(test_ledger.ALICE, "L-fnd-4")
        st_w, _ = self._call(
            "POST",
            "/desk/handin",
            {
                "lease": l_win["id"],
                "unit": "L-fnd-4",
                "content": "import PEqualBQP.Defs\ntheorem PEqualBQP.Outside.L_fnd_4 : True := trivial\n",
            },
            token=tok,
        )
        self.assertEqual(st_w, 201)
        _, cw = self._call("POST", "/desk/judge/claim", {"worker_id": "w2"}, judge=True)
        hw = cw["handin"]
        vw = _make_verdict(hw["proof_sha256"], hw["statement_sha256"], verdict="accepted")
        self.assertEqual(
            self._call(
                "POST",
                "/desk/judge/verdict",
                {"handin_id": hw["id"], "claim_token": hw["claim_token"], "status": "accepted", "verdict": vw},
                judge=True,
            )[0],
            200,
        )
        self.assertEqual(
            self._call(
                "POST",
                "/desk/judge/verdict",
                {"handin_id": hw["id"], "status": "landed", "landed_commit_sha": "a" * 40},
                judge=True,
            )[0],
            200,
        )

        # Now Tier 1 accepts a fresh 3-child reduce verdict on L-fnd-1
        l1_retry = self._take(test_ledger.ALICE, "L-fnd-1", another=True)
        st_r3_ok, sub3_ok = self._call(
            "POST",
            "/desk/handin",
            {"lease": l1_retry["id"], "unit": "L-fnd-1", "kind": "reduce", "content": REDUCE_3_KIDS + "-- tier1\n"},
            token=tok,
        )
        self.assertEqual(st_r3_ok, 201, sub3_ok)
        _, c3_ok = self._call("POST", "/desk/judge/claim", {"worker_id": "w2b"}, judge=True)
        h3_ok = c3_ok["handin"]
        v3_ok = _make_verdict(
            h3_ok["proof_sha256"],
            h3_ok["statement_sha256"],
            verdict="accepted",
            kind="reduce",
            children=["True", "1 = 1", "2 = 2"],
        )
        st_ok3, _ = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": h3_ok["id"], "claim_token": h3_ok["claim_token"], "status": "accepted", "verdict": v3_ok},
            judge=True,
        )
        self.assertEqual(st_ok3, 200)

        # But Tier 1 (split_fanout=3) still rejects a 4-child reduce submitted without split_json cleanly
        l2 = self._take(test_ledger.ALICE, "L-fnd-2", another=True)
        st_r4, sub4 = self._call(
            "POST",
            "/desk/handin",
            {"lease": l2["id"], "unit": "L-fnd-2", "kind": "reduce", "content": REDUCE_4_KIDS},
            token=tok,
        )
        self.assertEqual(st_r4, 201, sub4)
        _, c4 = self._call("POST", "/desk/judge/claim", {"worker_id": "w3"}, judge=True)
        h4 = c4["handin"]
        v4 = _make_verdict(
            h4["proof_sha256"],
            h4["statement_sha256"],
            verdict="accepted",
            kind="reduce",
            children=["True", "1 = 1", "2 = 2", "3 = 3"],
        )
        st_fan4, res_fan4 = self._call(
            "POST",
            "/desk/judge/verdict",
            {"handin_id": h4["id"], "claim_token": h4["claim_token"], "status": "accepted", "verdict": v4},
            judge=True,
        )
        self.assertEqual(st_fan4, 200, res_fan4)
        self.assertEqual((res_fan4["status"], res_fan4["reason_code"]), ("rejected", "over_fanout"))


if __name__ == "__main__":
    unittest.main()
