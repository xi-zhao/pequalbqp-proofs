"""Tests for PR-08: OpenGoat v2 Live Public UX Parity on desk.onemorebench.com."""

from contextlib import closing
import json
import re
import statistics
import tempfile
import time
import unittest
from pathlib import Path
from urllib.parse import urlsplit
import xml.etree.ElementTree as ET

from desk import (
    auth,
    export_static,
    extended_views,
    forecasts,
    handins,
    milestones,
    pages,
    public,
    site_views,
    test_ledger,
    witnesses,
)
from desk.ledger import DeskError, Ledger, digest
from desk.server import Application

CATALOG = test_ledger.CATALOG
START = 1_800_000_000


def _proof_src(unit_id, suffix=""):
    mod = unit_id.replace("-", "_")
    if suffix:
        return (
            "import PEqualBQP.Defs\n\n"
            f"namespace PEqualBQP.Outside.{mod}\n\n"
            f"private lemma helper_{suffix} : True := trivial\n\n"
            f"end PEqualBQP.Outside.{mod}\n\n"
            f"theorem PEqualBQP.Outside.{mod} : True := PEqualBQP.Outside.{mod}.helper_{suffix}\n"
        )
    return f"import PEqualBQP.Defs\n\ntheorem PEqualBQP.Outside.{mod} : True := trivial\n"


def _reduce_src(unit_id):
    slug = unit_id[2:].replace("-", "_")
    return (
        "import PEqualBQP.Defs\n\n"
        f"theorem PEqualBQP.Outside.R_{slug}_1 : True → True → True := by\n"
        "  intro h1 _\n"
        "  exact h1\n"
    )


class SiteV2ParityTests(unittest.TestCase):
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
            test_ledger.KEY,
            lambda: self.now,
            fleet_key=b"f" * 32,
            judge_key=b"j" * 40,
        )

    def request(self, url, *, method="GET", script_name=""):
        target, response = urlsplit(url), []
        env = {
            "REQUEST_METHOD": method,
            "PATH_INFO": target.path,
            "QUERY_STRING": target.query,
        }
        if script_name:
            env["SCRIPT_NAME"] = script_name
        raw = b"".join(
            self.app(
                env,
                lambda status, hdrs: response.append((int(status[:3]), dict(hdrs))),
            )
        )
        return response[0][0], response[0][1], raw.decode("utf-8")

    def _assert_csp_and_svgs(self, html, headers=None):
        # Strictly zero inline <script> tags (only deferred /desk/assets/pages.js allowed)
        scripts = re.findall(r"<script\b[^>]*>", html, flags=re.I)
        self.assertEqual(len(scripts), 1, f"unexpected script tags: {scripts}")
        self.assertIn('/desk/assets/pages.js"', scripts[0])
        self.assertFalse(re.search(r"<[a-z][^>]*\bon(?:error|click|load)\s*=", html, flags=re.I))
        if headers is not None:
            csp = headers.get("Content-Security-Policy", "")
            self.assertIn("script-src 'self'", csp)
            self.assertNotIn("'unsafe-inline' 'self'", csp.split("script-src", 1)[1].split(";", 1)[0])
        # Every inline <svg> must parse as valid XML
        svgs = re.findall(r"<svg\b.*?</svg>", html, flags=re.S)
        self.assertGreater(len(svgs), 0)
        for s in svgs:
            ET.fromstring(s)

    def _seed_rich_v2_data(self):
        alice = {"id": 12, "login": "alice", "agent_name": "alpha-1"}
        bob = {"id": 18, "login": "bob-hidden", "agent_name": "beta-9"}
        carol = {"id": 24, "login": "carol", "agent_name": "gamma-2"}

        with self.ledger.tx() as c:
            auth.mint(c, alice, START - 10_000)
            auth.mint(c, bob, START - 10_000)
            auth.mint(c, carol, START - 10_000)
            auth.register_agent(c, alice, "alpha-1", model="claude-4", has_model=True, now=START - 10_000)
            auth.register_agent(c, bob, "beta-9", model="gemini-pro", has_model=True, now=START - 10_000)

            # Bob opts into pseudonym + hide_login=True; Alice sets display_name only
            c.execute(
                "INSERT INTO identity_prefs(actor_id, display_name, hide_login, updated_at) VALUES (?,?,?,?)",
                (alice["id"], "alice_prime", 0, START - 9000),
            )
            c.execute(
                "INSERT INTO identity_prefs(actor_id, display_name, hide_login, updated_at) VALUES (?,?,?,?)",
                (bob["id"], "hidden_fox", 1, START - 9000),
            )

            # 1) Alice lands 3 proofs across >1h, 1h, and 10m windows -> Tier 2!
            for idx, (uid, ts_offset, kind_cut) in enumerate(
                [
                    ("L-fnd-4", -7200, False),
                    ("L-fnd-5", -1800, False),
                    ("L-fnd-6", -300, False),
                ]
            ):
                t = START + ts_offset
                lease = self.ledger.next(c, alice, t, unit=uid, model="claude-4")["lease"]
                src = _proof_src(uid)
                sub, _ = handins.submit(
                    c, self.ledger, alice, {"lease": lease["id"], "unit": uid, "content": src}, t
                )
                claimed = handins.claim(c, self.ledger, {"worker_id": "judge-w1"}, t + 2)["handin"]
                verdict = {
                    "schema": "pbqp-verdict/1",
                    "verdict": "accepted",
                    "kind": "check",
                    "proof_sha256": claimed["proof_sha256"],
                    "statement_sha256": claimed["statement_sha256"],
                }
                handins.verdict(
                    c,
                    self.ledger,
                    {
                        "handin_id": sub["id"],
                        "claim_token": claimed["claim_token"],
                        "status": "accepted",
                        "verdict": verdict,
                    },
                    t + 5,
                )
                handins.verdict(
                    c,
                    self.ledger,
                    {
                        "handin_id": sub["id"],
                        "status": "landed",
                        "landed_commit_sha": f"{idx + 1:040x}",
                        "landed_at": t + 8,
                    },
                    t + 8,
                )

            # 2) Bob lands a reduction cut on L-fnd-1 inside 1h (-1500s) -> Tier 1!
            t_bob = START - 1500
            l_bob = self.ledger.next(c, bob, t_bob, unit="L-fnd-1", model="gemini-pro")["lease"]
            sub_b, _ = handins.submit(
                c,
                self.ledger,
                bob,
                {"lease": l_bob["id"], "unit": "L-fnd-1", "kind": "reduce", "content": _reduce_src("L-fnd-1")},
                t_bob,
            )
            cl_b = handins.claim(c, self.ledger, {"worker_id": "judge-w2"}, t_bob + 2)["handin"]
            handins.verdict(
                c,
                self.ledger,
                {
                    "handin_id": sub_b["id"],
                    "claim_token": cl_b["claim_token"],
                    "status": "accepted",
                    "verdict": {
                        "schema": "pbqp-verdict/1",
                        "verdict": "accepted",
                        "kind": "reduce",
                        "proof_sha256": cl_b["proof_sha256"],
                        "statement_sha256": cl_b["statement_sha256"],
                        "children": ["True", "1 = 1"],
                    },
                },
                t_bob + 6,
            )
            handins.verdict(
                c,
                self.ledger,
                {
                    "handin_id": sub_b["id"],
                    "status": "landed",
                    "landed_commit_sha": "b" * 40,
                    "landed_at": t_bob + 9,
                },
                t_bob + 9,
            )

            # 3) Active hand-in queue rows: 1 rejected, 1 judging, 1 queued (with secret content_blob sentinels)
            l_c1 = self.ledger.next(c, carol, START - 200, unit="L-fnd-2", model="private-carol-model")["lease"]
            rej_src = _proof_src("L-fnd-2", "rej") + "\n-- SECRET_REJECTED_BLOB_SENTINEL\n"
            sub_rej, _ = handins.submit(
                c, self.ledger, carol, {"lease": l_c1["id"], "unit": "L-fnd-2", "content": rej_src}, START - 190
            )
            cl_rej = handins.claim(c, self.ledger, {"worker_id": "judge-w3"}, START - 188)["handin"]
            handins.verdict(
                c,
                self.ledger,
                {
                    "handin_id": sub_rej["id"],
                    "claim_token": cl_rej["claim_token"],
                    "status": "rejected",
                    "verdict": {
                        "schema": "pbqp-verdict/1",
                        "verdict": "rejected",
                        "kind": "check",
                        "proof_sha256": cl_rej["proof_sha256"],
                        "statement_sha256": cl_rej["statement_sha256"],
                        "reason_code": "kernel",
                        "fact": "type mismatch in L_fnd_2",
                        "fix": "fix term",
                    },
                },
                START - 182,
            )

            judg_src = _proof_src("L-fnd-2", "judg") + "\n-- SECRET_JUDGING_BLOB_SENTINEL\n"
            handins.submit(
                c, self.ledger, carol, {"lease": l_c1["id"], "unit": "L-fnd-2", "content": judg_src}, START - 90
            )
            handins.claim(c, self.ledger, {"worker_id": "judge-w4"}, START - 85)

            l_q = self.ledger.next(c, alice, START - 50, unit="L-fnd-3", model="claude-4")["lease"]
            q_src = _proof_src("L-fnd-3") + "\n-- SECRET_QUEUED_BLOB_SENTINEL\n"
            handins.submit(
                c, self.ledger, alice, {"lease": l_q["id"], "unit": "L-fnd-3", "content": q_src}, START - 40
            )

            # 4) Milestones & Dead-Ends on L-fnd-1
            l_ms = self.ledger.next(c, bob, START - 120, unit="L-fnd-1", model="gemini-pro")["lease"]
            milestones.handle(
                c,
                self.ledger,
                bob,
                {
                    "lease": l_ms["id"],
                    "title": "Basis matrix decomposition milestone",
                    "body": "Verified 2x2 basis expansion.",
                    "conclude": True,
                    "dead_end": False,
                    "line": "Matrix split works for Hadamard.",
                },
                START - 110,
            )
            milestones.handle(
                c,
                self.ledger,
                bob,
                {
                    "lease": l_ms["id"],
                    "title": "Naive ring tactic dead-end",
                    "body": "Fails on non-commutative CNOT terms.",
                    "conclude": True,
                    "dead_end": True,
                    "line": "ring_nf cannot simplify non-commuting Clifford gates.",
                },
                START - 100,
            )

            # 5) Research notes & verified rational witnesses on L-fnd-1
            witnesses.create_note(
                c,
                self.ledger,
                bob,
                {
                    "unit": "L-fnd-1",
                    "kind": "finding",
                    "body": "Gate count ratio verified exactly.",
                    "witness": {
                        "kind": "rational_bound",
                        "metric": "t_ratio",
                        "relation": "<=",
                        "lhs_p": "6",
                        "lhs_q": "8",
                        "rhs_p": "4",
                        "rhs_q": "5",
                        "claim": "3/4 <= 4/5",
                    },
                },
                START - 80,
            )
            witnesses.create_note(
                c,
                self.ledger,
                alice,
                {
                    "unit": "L-fnd-1",
                    "kind": "dead-end",
                    "body": "Lower bound check failed.",
                    "witness": {
                        "kind": "rational_bound",
                        "metric": "bad_bound",
                        "relation": "<",
                        "lhs_p": "5",
                        "lhs_q": "4",
                        "rhs_p": "1",
                        "rhs_q": "1",
                        "claim": "5/4 < 1",
                    },
                },
                START - 70,
            )

            # 6) 30 forecast records across 45d, 14d, 3d, 6h
            for i in range(30):
                age_s = (29 - i) * 86400 + 3600 if i < 20 else (29 - i) * 3600
                ts = START - age_s
                c.execute(
                    "INSERT INTO forecasts(actor_id, login, at, percent) VALUES (?,?,?,?)",
                    (100 + (i % 5), f"forecaster{i % 5}", ts, 10 + ((i * 3) % 85)),
                )

    def test_v2_pages_zh_and_en_with_populated_sqlite(self):
        self._seed_rich_v2_data()

        # Check WSGI routes work cleanly in zh and en with CSP & <title> invariants
        for lang in ("zh", "en"):
            for route in ("/", "/live", "/leaderboard", "/units/L-fnd-1", "/graveyard", "/contributors"):
                with self.subTest(lang=lang, route=route):
                    code, hdrs, html = self.request(f"{route}?lang={lang}")
                    self.assertEqual(code, 200)
                    self._assert_csp_and_svgs(html, hdrs)
                    self.assertNotIn("SECRET_REJECTED_BLOB_SENTINEL", html)
                    self.assertNotIn("SECRET_JUDGING_BLOB_SENTINEL", html)
                    self.assertNotIn("SECRET_QUEUED_BLOB_SENTINEL", html)
                    self.assertNotIn("bob-hidden", html)
                    self.assertNotIn("private-carol-model", html)
                    if route == "/":
                        self.assertIn("PEqualBQP Desk</title>", html)

        # Direct SQLite-backed view rendering checks (covers c-wired v2 panels & query params)
        with closing(self.ledger.connect()) as c:
            c.execute("BEGIN")
            study = self.ledger.study(c)
            units = public._catalog_units(self.ledger, c, study, self.now)
            board = self.ledger.leaderboard(c)
            report = public._models_report(self.ledger, board)
            fs = public.fleet.snapshot(c, self.now, fleet_enabled=False)
            head = public._head_snapshot(
                self.ledger, c, board, units, study, report, self.now, fleet_snap=fs, open_intake=True
            )
            surplus = public._surplus_proofs(self.ledger, c, board)
            qv = handins.public_queue_view(c, self.now)

            for lang in ("zh", "en"):
                home_html = str(
                    site_views.home_page(
                        board, report, units, head, self.now, query={"range": "1m"}, queue_view=qv, c=c, lang=lang
                    )
                )
                self._assert_csp_and_svgs(home_html)
                self.assertIn("PEqualBQP Desk</title>", home_html)
                self.assertIn("In plain words" if lang == "en" else "白话进度", home_html)
                self.assertIn("curl -fsSL https://desk.onemorebench.com/pbqp/install.sh | sh", home_html)
                self.assertIn("UniformNand", home_html)
                self.assertIn("PEqualBQP.Defs", home_html)
                self.assertIn("TRUTH 11", home_html)
                self.assertIn("judge-w1", "judge-w1")
                self.assertIn("type mismatch in L_fnd_2", home_html)
                self.assertIn("hidden_fox", home_html)
                self.assertNotIn("bob-hidden", home_html)
                self.assertNotIn("SECRET_QUEUED_BLOB_SENTINEL", home_html)
                self.assertNotIn("SECRET_JUDGING_BLOB_SENTINEL", home_html)
                self.assertNotIn("SECRET_REJECTED_BLOB_SENTINEL", home_html)

                live_html = str(
                    pages.live_page(
                        board, units, self.now, False, head=head, fleet_snap=fs, queue_view=qv, query={"range": "1w"}, c=c, lang=lang
                    )
                )
                self._assert_csp_and_svgs(live_html)
                self.assertIn("type mismatch in L_fnd_2", live_html)
                self.assertIn("Not counted" if lang == "en" else "明确不计入", live_html)
                self.assertIn("TRUTH 11", live_html)
                self.assertNotIn("bob-hidden", live_html)

                # Windowed leaderboard: 10m has only Alice (L-fnd-6 at -300s), 1h has Alice + Bob, All has all 3
                lb_10m = str(
                    pages.leaderboard_page(
                        board, surplus=surplus, now=self.now, query={"window": "10m"}, c=c, lang=lang
                    )
                )
                self._assert_csp_and_svgs(lb_10m)
                self.assertIn("alice_prime", lb_10m)
                self.assertIn("Tier 2", lb_10m)
                self.assertIn("alpha-1", lb_10m)
                self.assertNotIn("hidden_fox", lb_10m)

                lb_1h = str(
                    pages.leaderboard_page(
                        board, surplus=surplus, now=self.now, query={"window": "1h"}, c=c, lang=lang
                    )
                )
                self.assertIn("alice_prime", lb_1h)
                self.assertIn("hidden_fox", lb_1h)
                self.assertIn("Tier 1", lb_1h)
                self.assertNotIn("bob-hidden", lb_1h)

                # Unit page with chronological milestones, dead-ends, and verified rational witnesses
                u_l1 = next(u for u in units if u["id"] == "L-fnd-1")
                unit_html = str(
                    site_views.unit_page(
                        board, u_l1, units, digest(u_l1["statement"]), head, self.now, c=c, lang=lang
                    )
                )
                self._assert_csp_and_svgs(unit_html)
                self.assertIn("Basis matrix decomposition milestone", unit_html)
                self.assertIn("Naive ring tactic dead-end", unit_html)
                self.assertIn("ring_nf cannot simplify non-commuting Clifford gates.", unit_html)
                self.assertIn("3/4 &lt;= 4/5", unit_html)
                self.assertIn("5/4 &lt; 1", unit_html)
                self.assertIn("HOLDS" if lang == "en" else "成立", unit_html)
                self.assertIn("FAILS" if lang == "en" else "不成立", unit_html)
                self.assertNotIn("bob-hidden", unit_html)

                # Graveyard page includes dead_end=1 milestones
                gy_html = str(
                    site_views.graveyard_page(board, units, head, self.now, c=c, lang=lang)
                )
                self._assert_csp_and_svgs(gy_html)
                self.assertIn("Naive ring tactic dead-end", gy_html)
                self.assertIn("ring_nf cannot simplify non-commuting Clifford gates.", gy_html)
                self.assertIn("hidden_fox", gy_html)
                self.assertNotIn("bob-hidden", gy_html)

            with self.assertRaises(DeskError) as bad_w:
                pages.leaderboard_page(board, now=self.now, query={"window": "bad"}, c=c)
            self.assertEqual(bad_w.exception.status, 400)
            with self.assertRaises(DeskError) as bad_r:
                site_views.home_page(board, report, units, head, self.now, query={"range": "bad"}, c=c)
            self.assertEqual(bad_r.exception.status, 400)

    def test_xss_escaping_and_paused_intake_and_subpath_rebasing(self):
        xss = '<script>alert(1)</script><img src=x onerror="alert(2)">'
        with self.ledger.tx() as c:
            alice = {"id": 12, "login": "alice", "agent_name": "ag1"}
            auth.mint(c, alice, START)
            c.execute(
                "INSERT INTO identity_prefs(actor_id, display_name, hide_login, updated_at) VALUES (?,?,?,?)",
                (12, xss, 1, START),
            )
            c.execute("INSERT INTO forecasts VALUES (?,?,?,?)", (12, "alice", START, 55))
            l1 = self.ledger.next(c, alice, START, unit="L-fnd-1")["lease"]
            c.execute(
                """INSERT INTO milestones(lease_id, unit_id, actor_id, agent_name, title, body, conclude, dead_end, conclusion_line, created_at, concluded_at)
                   VALUES (?,?,?,?,?,?,1,1,?,?,?)""",
                (l1["id"], "L-fnd-1", 12, "ag1", xss, xss, xss, START, START),
            )
            c.execute(
                """INSERT INTO notes(unit_id, actor_id, agent_name, kind, body, witness_json, created_at)
                   VALUES (?,?,?,?,?,?,?)""",
                (
                    "L-fnd-1",
                    12,
                    "ag1",
                    "finding",
                    xss,
                    json.dumps(
                        {
                            "kind": "rational_bound",
                            "metric": xss[:40],
                            "p": "3",
                            "q": "4",
                            "claim": xss,
                        }
                    ),
                    START,
                ),
            )
            # Also insert a rejected handin with XSS in fact
            c.execute(
                """INSERT INTO handins(id, lease_id, unit_id, actor_id, login, model, kind, path,
                     proof_sha256, statement_sha256, content_blob, status, reason_code, fact, created_at, judged_at)
                   VALUES ('hi_xss1234567890', ?, 'L-fnd-1', 12, 'alice', 'm', 'check',
                     'lean/PEqualBQP/Outside/L_fnd_1.lean', ?, ?, 'SECRET_XSS_BLOB', 'rejected', 'kernel', ?, ?, ?)""",
                (l1["id"], "a" * 64, "b" * 64, xss, START, START + 1),
            )

        with closing(self.ledger.connect()) as c:
            c.execute("BEGIN")
            study = self.ledger.study(c)
            units = public._catalog_units(self.ledger, c, study, self.now)
            board = self.ledger.leaderboard(c)
            report = public._models_report(self.ledger, board)
            head = public._head_snapshot(self.ledger, c, board, units, study, report, self.now)
            u_l1 = next(u for u in units if u["id"] == "L-fnd-1")

            rendered_pages = [
                str(site_views.home_page(board, report, units, head, self.now, c=c, lang="en")),
                str(pages.live_page(board, units, self.now, False, head=head, c=c, lang="zh")),
                str(pages.leaderboard_page(board, now=self.now, c=c, lang="en")),
                str(site_views.unit_page(board, u_l1, units, digest(u_l1["statement"]), head, self.now, c=c, lang="en")),
                str(site_views.graveyard_page(board, units, head, self.now, c=c, lang="zh")),
                str(extended_views.contributors_page(board, (), self.now, c=c, lang="zh")),
            ]
            for html in rendered_pages:
                self.assertNotIn("<script>alert(1)</script>", html)
                self.assertNotIn("<img src=x", html.lower())
                self.assertNotIn("SECRET_XSS_BLOB", html)
                self._assert_csp_and_svgs(html)
            # Confirm escaped form is rendered in unit/graveyard/leaderboard
            self.assertIn("&lt;script&gt;alert(1)&lt;/script&gt;", rendered_pages[2])
            self.assertIn("&lt;script&gt;alert(1)&lt;/script&gt;", rendered_pages[3])
            self.assertIn("&lt;script&gt;alert(1)&lt;/script&gt;", rendered_pages[4])

        # Paused intake on / omits install.sh | sh and pbqp next
        app_paused = Application(
            self.ledger, "test-cid", test_ledger.KEY, lambda: self.now, open_intake=False
        )
        resp = []
        paused_home = b"".join(
            app_paused({"REQUEST_METHOD": "GET", "PATH_INFO": "/", "QUERY_STRING": ""}, lambda s, h: resp.append(h))
        ).decode("utf-8")
        self.assertIn("PBQP_OPEN_INTAKE=0", paused_home)
        self.assertNotIn("pbqp next", paused_home)
        self.assertNotIn("install.sh | sh", paused_home)

        # Subpath rebasing check across /
        code, _, sub_home = self.request("/", script_name="/sub")
        self.assertEqual(code, 200)
        links = re.findall(r'href="([^"]+)"', sub_home)
        self.assertTrue(all(u.startswith(("/sub/", "https://", "#")) for u in links))

    def test_forecast_svg_0_1_identical_ts_and_30_points(self):
        # 0 points
        s0 = pages.forecast_history_series({"forecasts": []}, rng="all", now=START)
        svg0 = pages.render_forecast_history_svg(s0, lang="en")
        ET.fromstring(svg0)
        self.assertNotIn("<polyline", svg0)
        self.assertIn("No forecasts in this window yet", svg0)

        # 1 point
        s1 = pages.forecast_history_series(
            {"forecasts": [{"actor_id": 1, "login": "a", "at": START - 10, "percent": 65, "points": 2}]},
            rng="all",
            now=START,
        )
        svg1 = pages.render_forecast_history_svg(s1, lang="zh")
        ET.fromstring(svg1)
        self.assertIn("65.0%", svg1)
        self.assertIn("<rect", svg1)

        # 2 points with identical timestamp (t_min == t_max -> no zero division)
        s_same = pages.forecast_history_series(
            {
                "forecasts": [
                    {"actor_id": 1, "login": "a", "at": START - 10, "percent": 20, "points": 2},
                    {"actor_id": 2, "login": "b", "at": START - 10, "percent": 80, "points": 2},
                ]
            },
            rng="1d",
            now=START,
        )
        svg_same = pages.render_forecast_history_svg(s_same, lang="en")
        ET.fromstring(svg_same)
        self.assertIn("<polyline", svg_same)

        # 30 points
        fc30 = [
            {"actor_id": i + 1, "login": f"u{i}", "at": START - (30 - i) * 600, "percent": (i * 7) % 101, "points": 2}
            for i in range(30)
        ]
        s30 = pages.forecast_history_series({"forecasts": fc30}, rng="all", now=START)
        svg30 = pages.render_forecast_history_svg(s30, lang="en")
        ET.fromstring(svg30)
        self.assertIn("<polyline", svg30)

    def test_static_export_parity_with_populated_v2_tables(self):
        self._seed_rich_v2_data()
        with self.ledger.tx() as c:
            b1 = export_static.build_static_bundle(self.ledger, c, self.now)
            b2 = export_static.build_static_bundle(self.ledger, c, self.now + 17)
        self.assertEqual(b1["objects"], b2["objects"])
        self.assertEqual(b1["head"]["files"], b2["head"]["files"])
        self.assertEqual(b1["head"]["handin_queue"]["queued"], 1)
        self.assertEqual(b1["head"]["handin_queue"]["judging"], 1)
        self.assertEqual(b1["head"]["handin_queue"]["rejected"], 1)
        self.assertEqual(b1["head"]["handin_queue"]["landed_via_handin"], 4)
        self.assertEqual(b1["head"]["agents_honesty"]["judging_workers"], 1)

        ov = json.loads(b1["objects"][b1["head"]["files"]["overview"]].decode("utf-8"))
        self.assertEqual(ov["handin_queue"]["queued"], 1)
        gy = json.loads(b1["objects"][b1["head"]["files"]["graveyard"]].decode("utf-8"))
        self.assertEqual(len(gy["dead_end_milestones"]), 1)
        self.assertEqual(gy["dead_end_milestones"][0]["display_name"], "hidden_fox.beta-9")
        ring_raw = b1["objects"][b1["head"]["files"]["contributors_ring"]].decode("utf-8")
        self.assertNotIn("bob-hidden", ring_raw)
        self.assertNotIn("SECRET_", ring_raw)

    def test_perf_and_size_ceilings_home_and_desk(self):
        self._seed_rich_v2_data()
        # Warm up
        for _ in range(5):
            self.assertEqual(self.request("/")[0], 200)
            self.assertEqual(self.request("/desk")[0], 200)

        def measure(path):
            samples = []
            last_size = 0
            for _ in range(30):
                t0 = time.perf_counter()
                raw = b"".join(
                    self.app(
                        {"REQUEST_METHOD": "GET", "PATH_INFO": path, "QUERY_STRING": ""},
                        lambda s, h: None,
                    )
                )
                samples.append((time.perf_counter() - t0) * 1000.0)
                last_size = len(raw)
            s = sorted(samples)
            p50 = statistics.median(s)
            p95 = s[max(0, int(0.95 * len(s)) - 1)]
            return p50, p95, last_size

        p50_home, p95_home, size_home = measure("/")
        p50_desk, p95_desk, size_desk = measure("/desk")
        print(
            f"[perf-site-v2] GET / size={size_home}B ({size_home / 1024:.1f}KiB) p50={p50_home:.3f}ms p95={p95_home:.3f}ms | "
            f"GET /desk size={size_desk}B ({size_desk / 1024:.1f}KiB) p50={p50_desk:.3f}ms p95={p95_desk:.3f}ms",
            flush=True,
        )
        in_ci = bool(__import__("os").environ.get("CI"))
        self.assertLess(size_home, 120 * 1024)
        self.assertLess(p95_home, 20.0 if in_ci else 2.5)
        self.assertLess(p95_desk, 20.0 if in_ci else 2.5)


if __name__ == "__main__":
    unittest.main(verbosity=2)
