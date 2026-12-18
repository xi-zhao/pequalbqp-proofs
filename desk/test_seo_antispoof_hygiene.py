"""Regression tests for Desk SEO (/robots.txt, /sitemap.xml), display_name anti-spoofing, and 2GB-VPS SQLite/cache hygiene."""

from contextlib import closing
from hashlib import sha256
import inspect
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from urllib.parse import urlsplit
import xml.etree.ElementTree as ET

from desk import attribution, auth, fairness, fleet, forecasts, handins, public, test_ledger
from desk.ledger import Ledger, digest
from desk.server import Application

CATALOG = test_ledger.CATALOG
RECEIPT_KEY = b"r" * 32
JUDGE_KEY = b"j" * 40
FLEET_KEY = b"f" * 40
START = 1_800_000_000
SITEMAP_NS = "http://www.sitemaps.org/schemas/sitemap/0.9"


def _proof_src(unit_id, suffix=""):
    mod = unit_id.replace("-", "_")
    tag = f"\n-- {suffix}\n" if suffix else "\n"
    return f"import PEqualBQP.Defs\n{tag}theorem PEqualBQP.Outside.{mod} : True := trivial\n"


def _reduce_src(unit_id, slot=1):
    slug = unit_id[2:].replace("-", "_")
    return (
        "import PEqualBQP.Defs\n\n"
        f"theorem PEqualBQP.Outside.R_{slug}_{slot} : True → True → True := by\n"
        "  intro h1 _\n"
        "  exact h1\n"
    )


class SeoAntispoofHygieneTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.now = START
        self.ledger = Ledger(
            self.tmp / "desk.sqlite",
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

    def _call(self, method, url, body=None, *, token=None):
        target = urlsplit(url)
        raw = json.dumps(body).encode("utf-8") if body is not None else b""
        env = {
            "REQUEST_METHOD": method,
            "PATH_INFO": target.path,
            "QUERY_STRING": target.query,
        }
        if method == "POST":
            env.update(
                CONTENT_TYPE="application/json",
                CONTENT_LENGTH=str(len(raw)),
                **{"wsgi.input": io.BytesIO(raw)},
            )
        if token is not None:
            env["HTTP_AUTHORIZATION"] = "Bearer " + token
        resp = []
        out = b"".join(self.app(env, lambda s, h: resp.append((int(s[:3]), dict(h)))))
        return resp[0][0], resp[0][1], out.decode("utf-8")

    # 1. SEO: /robots.txt & /sitemap.xml
    def test_robots_txt_and_sitemap_xml_endpoints(self):
        code, hdrs, txt = self._call("GET", "/robots.txt")
        self.assertEqual(code, 200)
        self.assertEqual(hdrs.get("Content-Type"), "text/plain; charset=utf-8")
        self.assertIn("User-agent: *", txt)
        self.assertIn("Allow: /", txt)
        self.assertIn("Sitemap: https://desk.onemorebench.com/sitemap.xml", txt)

        h_code, h_hdrs, h_body = self._call("HEAD", "/robots.txt")
        self.assertEqual(h_code, 200)
        self.assertEqual(h_hdrs.get("Content-Type"), "text/plain; charset=utf-8")
        self.assertEqual(h_body, "")
        self.assertEqual(self._call("GET", "/robots.txt?bad=1")[0], 400)
        st_post, post_hdrs, _ = self._call("POST", "/robots.txt", {})
        self.assertEqual(st_post, 405)
        self.assertEqual(post_hdrs.get("Allow"), "GET, HEAD")

        # Land a reduction cut so a spawned L-child-* unit also exists in current catalog.
        alice = {"id": 101, "login": "alice"}
        with self.ledger.tx() as c:
            lease = self.ledger.next(c, alice, self.now - 100, unit="L-fnd-1", mode="reduce")["lease"]
            sub, _ = handins.submit(
                c,
                self.ledger,
                alice,
                {"lease": lease["id"], "unit": "L-fnd-1", "kind": "reduce", "content": _reduce_src("L-fnd-1")},
                self.now - 90,
            )
            cl = handins.claim(c, self.ledger, {"worker_id": "w1"}, self.now - 80)["handin"]
            handins.verdict(
                c,
                self.ledger,
                {
                    "handin_id": sub["id"],
                    "claim_token": cl["claim_token"],
                    "status": "accepted",
                    "verdict": {
                        "schema": "pbqp-verdict/1",
                        "verdict": "accepted",
                        "kind": "reduce",
                        "proof_sha256": cl["proof_sha256"],
                        "statement_sha256": cl["statement_sha256"],
                        "children": ["True", "1 = 1"],
                    },
                },
                self.now - 70,
            )
            handins.verdict(
                c,
                self.ledger,
                {
                    "handin_id": sub["id"],
                    "status": "landed",
                    "landed_commit_sha": "a" * 40,
                    "landed_at": self.now - 60,
                },
                self.now - 60,
            )
            study = self.ledger.study(c)
            expected_units = set(self.ledger.catalog(study).keys())
        self.assertTrue(any(uid.startswith("L-child-") for uid in expected_units))

        s_code, s_hdrs, xml_txt = self._call("GET", "/sitemap.xml")
        self.assertEqual(s_code, 200)
        self.assertEqual(s_hdrs.get("Content-Type"), "application/xml; charset=utf-8")
        root = ET.fromstring(xml_txt)
        self.assertEqual(root.tag, f"{{{SITEMAP_NS}}}urlset")
        locs = {
            el.text
            for el in root.findall(f"{{{SITEMAP_NS}}}url/{{{SITEMAP_NS}}}loc")
            if el.text
        }
        required_pages = (
            "/",
            "/live",
            "/desk",
            "/programs",
            "/leaderboard",
            "/models",
            "/how",
            "/map",
            "/plan",
            "/atlas",
            "/vocabulary",
            "/papers",
            "/calendar",
            "/feed",
            "/contributors",
            "/graveyard",
            "/reproduce",
            "/status",
        )
        for p in required_pages:
            self.assertIn(f"https://desk.onemorebench.com{p}", locs)
        for uid in expected_units:
            self.assertIn(f"https://desk.onemorebench.com/units/{uid}", locs)

        sh_code, sh_hdrs, sh_body = self._call("HEAD", "/sitemap.xml")
        self.assertEqual(sh_code, 200)
        self.assertEqual(sh_hdrs.get("Content-Type"), "application/xml; charset=utf-8")
        self.assertEqual(sh_body, "")
        self.assertEqual(self._call("GET", "/sitemap.xml?bad=1")[0], 400)
        self.assertEqual(self._call("POST", "/sitemap.xml", {})[0], 405)

        with patch.dict(os.environ, {"PBQP_DESK_PUBLIC_URL": "https://mirror.example.org/"}):
            _, _, m_rob = self._call("GET", "/robots.txt")
            _, _, m_map = self._call("GET", "/sitemap.xml")
            self.assertIn("Sitemap: https://mirror.example.org/sitemap.xml", m_rob)
            self.assertIn("<loc>https://mirror.example.org/live</loc>", m_map)

    # 2. Anti-Spoofing: display_name uniqueness
    def test_display_name_anti_spoofing_across_logins_and_pseudonyms(self):
        alice = {"id": 11, "login": "AliceDev"}
        bob = {"id": 12, "login": "bob_prover"}
        carol = {"id": 13, "login": "carol_only_lease"}
        dave = {"id": 14, "login": "dave_only_contrib"}
        eve = {"id": 15, "login": "eve_only_forecast"}
        with self.ledger.tx() as c:
            tok_a = auth.mint(c, alice, self.now)
            tok_b = auth.mint(c, bob, self.now)
            # Actors without active sessions whose logins exist in ledger tables:
            self.ledger.next(c, carol, self.now, unit="L-fnd-2")
            c.execute(
                """INSERT INTO contributions(
                       contribution_id, pr, handin_id, unit_id, path, actor_id, login,
                       agent_name, head, merge_sha, run_id, merged_at, reduction, points, reason, lease_id, model
                   ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                ("pr:901", 901, None, "L-fnd-3", "lean/PEqualBQP/Outside/L_fnd_3.lean", dave["id"], dave["login"], None, "1" * 40, "2" * 40, 1, self.now, 0, 15, "first", None, "m"),
            )
            forecasts.record(c, eve, self.now, 50)
            c.execute(
                "INSERT INTO receipts(kind, pr, head, base, path, unit_id, payload) VALUES (?,?,?,?,?,?,?)",
                ("accepted", 902, "3" * 40, "4" * 40, "lean/PEqualBQP/Outside/L_fnd_4.lean", "L-fnd-4", json.dumps({"actor_id": 16, "login": "frank_receipt"})),
            )

        # Bob cannot spoof Alice's login (case-insensitive, stripped), nor Carol/Dave/Eve/Frank logins
        for spoof in (
            "alicedev",
            "ALICEDEV",
            "  AliceDev  ",
            "CAROL_ONLY_LEASE",
            "dave_only_contrib",
            "Eve_Only_Forecast",
            "FRANK_RECEIPT",
        ):
            st, _, err = self._call(
                "POST",
                "/desk/profile",
                {"display_name": spoof, "x": "@bob_real"},
                token=tok_b,
            )
            self.assertEqual(st, 409, (spoof, err))
            # Atomic refusal: public_attribution should NOT have been partially updated.
            with closing(self.ledger.connect()) as c:
                self.assertEqual(attribution.profile_of(c, bob["id"])["links"], {})
                with self.assertRaises(ValueError):
                    attribution.update(c, bob["id"], {"display_name": spoof}, now=self.now)

        # Alice CAN set her display_name matching her own login (case-insensitively)
        st_self_login, _, raw_a = self._call(
            "POST",
            "/desk/profile",
            {"display_name": "alicedev"},
            token=tok_a,
        )
        self.assertEqual(st_self_login, 200, raw_a)
        self.assertEqual(json.loads(raw_a)["display_name"], "alicedev")

        # Bob sets a distinct pseudonym with hide_login=True
        st_b, _, raw_b = self._call(
            "POST",
            "/desk/profile",
            {"display_name": "Quantum_Fox", "hide_login": True},
            token=tok_b,
        )
        self.assertEqual(st_b, 200, raw_b)
        self.assertEqual(json.loads(raw_b)["display_name"], "Quantum_Fox")

        # Bob can re-set / re-case his own display_name
        st_b_same, _, raw_b2 = self._call(
            "POST",
            "/desk/profile",
            {"display_name": "  quantum_fox  ", "hide_login": True},
            token=tok_b,
        )
        self.assertEqual(st_b_same, 200, raw_b2)
        self.assertEqual(json.loads(raw_b2)["display_name"], "quantum_fox")

        # Alice cannot steal Bob's existing display_name (case-insensitively, stripped)
        for steal in ("Quantum_Fox", "QUANTUM_FOX", "  quantum_fox "):
            st_steal, _, err_steal = self._call(
                "POST",
                "/desk/profile",
                {"display_name": steal},
                token=tok_a,
            )
            self.assertEqual(st_steal, 409, (steal, err_steal))
            with closing(self.ledger.connect()) as c:
                with self.assertRaises(ValueError):
                    attribution.update(c, alice["id"], {"display_name": steal}, now=self.now)

        # Once Bob clears his display_name back to None, Alice can claim it
        st_clear, _, raw_b3 = self._call(
            "POST",
            "/desk/profile",
            {"display_name": None},
            token=tok_b,
        )
        self.assertEqual(st_clear, 200, raw_b3)
        self.assertIsNone(json.loads(raw_b3)["display_name"])

        st_claim, _, raw_a2 = self._call(
            "POST",
            "/desk/profile",
            {"display_name": "Quantum_Fox"},
            token=tok_a,
        )
        self.assertEqual(st_claim, 200, raw_a2)
        self.assertEqual(json.loads(raw_a2)["display_name"], "Quantum_Fox")

    # 3A. 2GB-VPS SQLite & Cache Hygiene: _bundle_state_version O(1) watermarks
    def test_bundle_state_version_avoids_unbounded_group_concat_and_invalidates_cleanly(self):
        src = inspect.getsource(public._bundle_state_version)
        # Ensure receipts and fleet_seats queries do not use group_concat
        receipts_block = src.split("FROM receipts", 1)[0]
        fleet_block = src.split("FROM fleet_seats", 1)[0].split("FROM pr_activity", 1)[-1]
        self.assertNotIn("group_concat", receipts_block)
        self.assertNotIn("group_concat", fleet_block)

        with self.ledger.tx() as c:
            for pr in range(1, 35):
                payload = {
                    "kind": "accepted",
                    "pr": pr,
                    "head": f"{pr:040x}",
                    "base": "b" * 40,
                    "unit": "L-fnd-1",
                    "path": "lean/PEqualBQP/Outside/L_fnd_1.lean",
                    "actor_id": 500 + pr,
                    "login": f"user_{pr}",
                    "sha256": f"{pr:064x}",
                    "statement_sha256": digest(self.ledger.units["L-fnd-1"]["statement"]),
                    "run_id": 1000 + pr,
                    "head_seen_at": self.now - 100,
                    "verdict_mode": "prove",
                }
                c.execute(
                    "INSERT INTO receipts(kind, pr, head, base, path, unit_id, payload) VALUES (?,?,?,?,?,?,?)",
                    ("accepted", pr, payload["head"], payload["base"], payload["path"], "L-fnd-1", json.dumps(payload)),
                )
            fleet.record_heartbeat(
                c,
                {
                    "seat_id": "prover-1",
                    "name": "Prover One",
                    "role": "prover",
                    "model": "gpt-5",
                    "status": "working",
                    "current_unit": "L-fnd-1",
                    "planned_work": "Working on alpha " + ("x" * 160),
                    "note": "Initial note",
                    "ttl_s": 600,
                },
                self.now,
            )

        with closing(self.ledger.connect()) as c:
            c.execute("BEGIN")
            v0 = public._bundle_state_version(self.ledger, c, self.now, fleet_enabled=True, open_intake=True)
            # Every element in v0 for receipts/fleet_seats should be bounded O(1) scalars
            for item in v0:
                if isinstance(item, str):
                    self.assertLess(len(item), 128)

        # Warm bundle cache via /desk/data/head.json
        _, _, head_raw1 = self._call("GET", "/desk/data/head.json")
        head1 = json.loads(head_raw1)
        seats1 = json.loads(self._call("GET", f"/desk/data/{head1['files']['seats']}")[2])
        self.assertEqual(seats1["seats"][0]["current_unit"], "L-fnd-1")

        # Update fleet seat in the EXACT SAME second (self.now unchanged!) and same-length current_unit ("L-fnd-1" -> "L-fnd-2")
        with self.ledger.tx() as c:
            fleet.record_heartbeat(
                c,
                {
                    "seat_id": "prover-1",
                    "name": "Prover One",
                    "role": "prover",
                    "model": "gpt-5",
                    "status": "working",
                    "current_unit": "L-fnd-2",
                    "planned_work": "Working on betaa " + ("y" * 160),
                    "note": "Initial not2",
                    "ttl_s": 600,
                },
                self.now,
            )
            v1 = public._bundle_state_version(self.ledger, c, self.now, fleet_enabled=True, open_intake=True)
            self.assertNotEqual(v0, v1)

        _, _, head_raw2 = self._call("GET", "/desk/data/head.json")
        head2 = json.loads(head_raw2)
        seats2 = json.loads(self._call("GET", f"/desk/data/{head2['files']['seats']}")[2])
        self.assertEqual(seats2["seats"][0]["current_unit"], "L-fnd-2")

        # Mutate a receipt's verdict_mode in place with same/different string lengths ("prove" -> "refute" -> "reduce")
        with self.ledger.tx() as c:
            row = c.execute("SELECT payload FROM receipts WHERE pr=1").fetchone()
            p = json.loads(row[0])
            p["verdict_mode"] = "refute"
            c.execute("UPDATE receipts SET payload=? WHERE pr=1", (json.dumps(p),))
            v2 = public._bundle_state_version(self.ledger, c, self.now, fleet_enabled=True, open_intake=True)
            self.assertNotEqual(v1, v2)
            p["verdict_mode"] = "reduce"
            c.execute("UPDATE receipts SET payload=? WHERE pr=1", (json.dumps(p),))
            v3 = public._bundle_state_version(self.ledger, c, self.now, fleet_enabled=True, open_intake=True)
            self.assertNotEqual(v2, v3)

    # 3B. 2GB-VPS SQLite & Cache Hygiene: prune_terminal_payloads in desk/handins.py
    def test_prune_terminal_payloads_clears_old_rejected_and_fault_only(self):
        alice = {"id": 21, "login": "alice"}
        bob = {"id": 22, "login": "bob"}
        carol = {"id": 23, "login": "carol"}
        old_t = self.now - (8 * 86400)
        recent_t = self.now - (2 * 86400)

        split_payload = json.dumps(
            {
                "pbqp_split": 1,
                "parent": "L-fnd-1",
                "children": ["True", "1 = 1"],
                "lean": _reduce_src("L-fnd-1", 1),
            }
        )

        with self.ledger.tx() as c:
            l_old = self.ledger.next(c, alice, old_t - 100, unit="L-fnd-1")["lease"]
            l_recent = self.ledger.next(c, bob, recent_t - 100, unit="L-fnd-2")["lease"]
            l_live = self.ledger.next(c, carol, old_t - 100, unit="L-fnd-3")["lease"]

            rows = [
                ("hi_old_rej", l_old["id"], "L-fnd-1", alice["id"], alice["login"], "reduce", "lean/PEqualBQP/Outside/R_fnd_1_1.lean", split_payload, _reduce_src("L-fnd-1", 1), "rejected", old_t, '{"verdict":"rejected","reason_code":"kernel"}', "kernel", "bad term", "fix term"),
                ("hi_old_fault", l_old["id"], "L-fnd-1", alice["id"], alice["login"], "check", "lean/PEqualBQP/Outside/L_fnd_1.lean", None, _proof_src("L-fnd-1", "fault"), "fault", old_t, '{"verdict":"fault","reason_code":"oom"}', "oom", "oom", "retry"),
                ("hi_recent_rej", l_recent["id"], "L-fnd-2", bob["id"], bob["login"], "check", "lean/PEqualBQP/Outside/L_fnd_2.lean", None, _proof_src("L-fnd-2", "rec_rej"), "rejected", recent_t, '{"verdict":"rejected"}', "kernel", "bad", "fix"),
                ("hi_recent_fault", l_recent["id"], "L-fnd-2", bob["id"], bob["login"], "check", "lean/PEqualBQP/Outside/L_fnd_2.lean", None, _proof_src("L-fnd-2", "rec_fault"), "fault", recent_t, '{"verdict":"fault"}', "oom", "oom", "retry"),
                ("hi_old_landed", l_live["id"], "L-fnd-3", carol["id"], carol["login"], "check", "lean/PEqualBQP/Outside/L_fnd_3.lean", None, _proof_src("L-fnd-3", "landed"), "landed", old_t, '{"verdict":"accepted"}', None, "ok", ""),
                ("hi_old_accepted", l_live["id"], "L-fnd-3", carol["id"], carol["login"], "check", "lean/PEqualBQP/Outside/L_fnd_3.lean", None, _proof_src("L-fnd-3", "acc"), "accepted", old_t, '{"verdict":"accepted"}', None, "ok", ""),
                ("hi_old_queued", l_live["id"], "L-fnd-3", carol["id"], carol["login"], "check", "lean/PEqualBQP/Outside/L_fnd_3.lean", None, _proof_src("L-fnd-3", "queued"), "queued", None, None, None, None, None),
                ("hi_old_judging", l_live["id"], "L-fnd-3", carol["id"], carol["login"], "check", "lean/PEqualBQP/Outside/L_fnd_3.lean", None, _proof_src("L-fnd-3", "judging"), "judging", None, None, None, None, None),
            ]
            for idx, (hid, lid, uid, aid, login, kind, path, sj, blob, status, j_at, vj, rc, fact, fix) in enumerate(rows):
                psha = sha256(blob.encode("utf-8")).hexdigest()
                ssha = digest(self.ledger.units[uid]["statement"])
                c.execute(
                    """INSERT INTO handins(
                         id, lease_id, unit_id, actor_id, login, agent_name, model, kind, path,
                         proof_sha256, statement_sha256, split_json, content_blob, status,
                         retry_count, verdict_json, verdict_sha256, reason_code, fact, fix,
                         created_at, judged_at, landed_at
                       ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                    (
                        hid,
                        lid,
                        uid,
                        aid,
                        login,
                        "agent-1",
                        "gpt-5",
                        kind,
                        path,
                        psha,
                        ssha,
                        sj,
                        blob,
                        status,
                        2 if status == "fault" else 0,
                        vj,
                        sha256(
                            json.dumps(json.loads(vj), separators=(",", ":"), sort_keys=True).encode()
                        ).hexdigest()
                        if vj
                        else None,
                        rc,
                        fact,
                        fix,
                        old_t - 60 + idx if j_at is None else j_at - 60,
                        j_at,
                        old_t if status == "landed" else None,
                    ),
                )

            # dry_run=True submit must NOT prune old payloads
            l_dry = self.ledger.next(c, carol, self.now - 10, unit="L-fnd-4", another=True)["lease"]
            handins.submit(
                c,
                self.ledger,
                carol,
                {"lease": l_dry["id"], "unit": "L-fnd-4", "content": _proof_src("L-fnd-4"), "dry_run": True},
                self.now,
            )
            self.assertNotEqual(
                c.execute("SELECT content_blob FROM handins WHERE id='hi_old_rej'").fetchone()[0],
                "",
            )

            # Calling prune_terminal_payloads directly clears ONLY old rejected/fault rows
            pruned = handins.prune_terminal_payloads(c, self.now)
            self.assertEqual(pruned, 2)
            self.assertEqual(handins.prune_terminal_payloads(c, self.now), 0)

            old_rej = c.execute("SELECT * FROM handins WHERE id='hi_old_rej'").fetchone()
            self.assertEqual(old_rej["content_blob"], "")
            self.assertIsNone(old_rej["split_json"])
            self.assertEqual(old_rej["proof_sha256"], sha256(_reduce_src("L-fnd-1", 1).encode("utf-8")).hexdigest())
            self.assertEqual(old_rej["statement_sha256"], digest(self.ledger.units["L-fnd-1"]["statement"]))
            self.assertEqual(old_rej["verdict_json"], '{"verdict":"rejected","reason_code":"kernel"}')
            self.assertEqual(old_rej["reason_code"], "kernel")
            self.assertEqual(old_rej["fact"], "bad term")
            self.assertEqual(old_rej["fix"], "fix term")
            self.assertEqual(old_rej["actor_id"], alice["id"])
            self.assertEqual(old_rej["login"], alice["login"])

            old_fault = c.execute("SELECT * FROM handins WHERE id='hi_old_fault'").fetchone()
            self.assertEqual(old_fault["content_blob"], "")
            self.assertIsNone(old_fault["split_json"])
            self.assertEqual(old_fault["verdict_json"], '{"verdict":"fault","reason_code":"oom"}')
            self.assertEqual(old_fault["retry_count"], 2)

            for preserved_id in (
                "hi_recent_rej",
                "hi_recent_fault",
                "hi_old_landed",
                "hi_old_accepted",
                "hi_old_queued",
                "hi_old_judging",
            ):
                kept = c.execute("SELECT content_blob FROM handins WHERE id=?", (preserved_id,)).fetchone()
                self.assertNotEqual(kept["content_blob"], "", preserved_id)

            # Verify audit/public views & verdict replay & cooldowns stay intact after pruning
            qv = handins.public_queue_view(c, self.now)
            by_id = {r["id"]: r for r in qv["recent"]}
            self.assertEqual(by_id["hi_old_rej"]["reason_code"], "kernel")
            self.assertEqual(by_id["hi_old_fault"]["reason_code"], "oom")
            self.assertGreaterEqual(fairness.cooldown_info(c, alice["id"], self.now)["consecutive_rejections"], 1)
            rep = handins.verdict(
                c,
                self.ledger,
                {"handin_id": "hi_old_rej", "status": "rejected", "verdict": {"verdict": "rejected", "reason_code": "kernel"}},
                self.now,
            )
            self.assertTrue(rep["idempotent"])

            # Verify automatic pruning triggers on non-dry-run submit() when advancing clock past recent rows
            later = recent_t + (7 * 86400) + 1
            l_sub = self.ledger.next(c, carol, later - 10, unit="L-fnd-5", another=True)["lease"]
            handins.submit(
                c,
                self.ledger,
                carol,
                {"lease": l_sub["id"], "unit": "L-fnd-5", "content": _proof_src("L-fnd-5")},
                later,
            )
            self.assertEqual(c.execute("SELECT content_blob FROM handins WHERE id='hi_recent_rej'").fetchone()[0], "")
            self.assertEqual(c.execute("SELECT content_blob FROM handins WHERE id='hi_recent_fault'").fetchone()[0], "")

            # Verify claim() also triggers prune_terminal_payloads on newly aged terminal rows
            l_new_rej = self.ledger.next(c, alice, later + 10, unit="L-fnd-6", another=True)["lease"]
            sub_r2, _ = handins.submit(
                c, self.ledger, alice, {"lease": l_new_rej["id"], "unit": "L-fnd-6", "content": _proof_src("L-fnd-6", "r2")}, later + 20
            )
            cl_r2 = None
            while True:
                claimed = handins.claim(c, self.ledger, {"worker_id": "w-prune"}, later + 30)
                self.assertTrue(claimed["claimed"])
                if claimed["handin"]["id"] == sub_r2["id"]:
                    cl_r2 = claimed["handin"]
                    break
            handins.verdict(
                c,
                self.ledger,
                {"handin_id": sub_r2["id"], "claim_token": cl_r2["claim_token"], "status": "rejected", "reason_code": "kernel"},
                later + 40,
            )
            handins.claim(c, self.ledger, {"worker_id": "w-prune"}, later + 40 + (7 * 86400) + 1)
            self.assertEqual(c.execute("SELECT content_blob FROM handins WHERE id=?", (sub_r2["id"],)).fetchone()[0], "")


if __name__ == "__main__":
    unittest.main(verbosity=2)
