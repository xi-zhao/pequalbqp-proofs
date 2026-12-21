"""Behavioral tests for first-time-visitor UX, trust reconciliation, and navigation."""

from contextlib import closing
import json
import re
import subprocess
import tempfile
import unittest
from pathlib import Path
from urllib.parse import urlsplit

from desk import auth, fleet, handins, pages, public, test_ledger
from desk.ledger import Ledger
from desk.server import Application

START = 1_800_000_000


def _proof_src(unit_id):
    mod = unit_id.replace("-", "_")
    return f"import PEqualBQP.Defs\n\ntheorem PEqualBQP.Outside.{mod} : True := trivial\n"


def _reduce_src(unit_id):
    slug = unit_id[2:].replace("-", "_")
    return (
        "import PEqualBQP.Defs\n\n"
        f"theorem PEqualBQP.Outside.R_{slug}_1 : True → True → True := by\n"
        "  intro h1 _\n"
        "  exact h1\n"
    )


class FirstTimeUxTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.now = START
        self.ledger = Ledger(
            self.tmp / "desk.sqlite",
            test_ledger.CATALOG,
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

    def request(self, url):
        target, response = urlsplit(url), []
        raw = b"".join(
            self.app(
                {"REQUEST_METHOD": "GET", "PATH_INFO": target.path, "QUERY_STRING": target.query},
                lambda status, hdrs: response.append((int(status[:3]), dict(hdrs))),
            )
        )
        return response[0][0], response[0][1], raw.decode("utf-8")

    def _land_pr_proof(self, c, actor, unit_id, *, pr, model, at, lease_id=None, path_prefix=None, reduction=None):
        stmt = self.ledger.units[unit_id]["statement"]
        path = path_prefix or f"lean/PEqualBQP/Outside/{unit_id.replace('-', '_')}.lean"
        common = dict(
            repo=test_ledger.REPO,
            pr=pr,
            head=f"{pr:040x}",
            base="b" * 40,
            actor_id=actor["id"],
            login=actor["login"],
            path=path,
            sha256=f"{pr:064x}",
        )
        acc = dict(
            common,
            kind="accepted",
            environment=self.ledger.environment,
            unit=unit_id,
            run_id=pr * 10 + 1,
            head_seen_at=at - 10,
            statement_sha256=test_ledger.digest(stmt),
        )
        if reduction is not None:
            acc["verdict_mode"] = "reduce"
            acc["reduction"] = {
                "environment": self.ledger.environment,
                "imports": ["PEqualBQP.Defs"],
                "statement": stmt,
                "practice_only": False,
                "children": reduction,
            }
        self.ledger.receipt(c, acc)
        self.ledger.receipt(
            c,
            dict(
                common,
                kind="merged",
                merge_sha=f"{pr + 100:040x}",
                opened_at=at - 10,
                merged_at=at,
                lease_id=lease_id,
                run_id=pr * 10 + 2,
            ),
        )

    def _land_handin(self, c, actor, unit_id, *, model, at, agent_name=None, kind="check"):
        if agent_name:
            auth.register_agent(c, actor, agent_name, model=model, has_model=True, now=at - 30)
            actor = dict(actor, agent_name=agent_name)
        lease = self.ledger.next(
            c, actor, at - 20, unit=unit_id, mode="reduce" if kind == "reduce" else "check", model=model, another=True
        )["lease"]
        src = _reduce_src(unit_id) if kind == "reduce" else _proof_src(unit_id)
        sub, _ = handins.submit(
            c, self.ledger, actor, {"lease": lease["id"], "unit": unit_id, "kind": kind, "content": src}, at - 15
        )
        claimed = handins.claim(c, self.ledger, {"worker_id": "judge-ux"}, at - 12)["handin"]
        verdict = {
            "schema": "pbqp-verdict/1",
            "verdict": "accepted",
            "kind": kind,
            "proof_sha256": claimed["proof_sha256"],
            "statement_sha256": claimed["statement_sha256"],
        }
        if kind == "reduce":
            verdict["children"] = ["True", "1 = 1"]
        handins.verdict(
            c,
            self.ledger,
            {"handin_id": sub["id"], "claim_token": claimed["claim_token"], "status": "accepted", "verdict": verdict},
            at - 8,
        )
        handins.verdict(
            c,
            self.ledger,
            {"handin_id": sub["id"], "status": "landed", "landed_commit_sha": f"{at:040x}"[-40:], "landed_at": at},
            at,
        )
        return sub

    def test_synthetic_labels_excluded_and_ticker_deduplicated(self):
        self.assertTrue(pages.is_synthetic_model_label("codex-e2e-trial"))
        self.assertTrue(pages.is_synthetic_model_label("smoke_check"))
        self.assertTrue(pages.is_synthetic_model_label("my-dummy-agent"))
        self.assertFalse(pages.is_synthetic_model_label("claude-opus-4-6"))
        self.assertFalse(pages.is_synthetic_model_label("trialism-pro"))

        alice = {"id": 11, "login": "alice"}
        bob = {"id": 12, "login": "bob"}
        with self.ledger.tx() as c:
            auth.mint(c, alice, START - 5000)
            auth.mint(c, bob, START - 5000)
            self._land_handin(
                c, alice, "L-fnd-1", model="claude-opus-4-6", agent_name="Claude-Opus-4-6", at=START - 200
            )
            self._land_handin(
                c, bob, "L-fnd-2", model="codex-e2e-trial", agent_name="codex-e2e-trial", at=START - 100
            )

        # Synthetic model excluded from /desk/models, /models, and / standings, while points stay intact in ledger
        _, _, models_raw = self.request("/desk/models")
        models_json = json.loads(models_raw)
        self.assertEqual([m["label"] for m in models_json["models"]], ["claude-opus-4-6"])

        _, _, head_raw = self.request("/desk/head")
        head_json = json.loads(head_raw)
        self.assertEqual(head_json["counters"]["checked"], 2)
        self.assertEqual(head_json["counters"]["total_points"], 130)

        for route in ("/", "/models", "/live"):
            code, _, html = self.request(route)
            self.assertEqual(code, 200)
            self.assertNotIn("codex-e2e-trial", html, route)

        # Duplicate agent_name vs model case-insensitively deduplicated on ticker and hand-in queue
        self.assertNotIn("@alice.Claude-Opus-4-6 · claude-opus-4-6", self.request("/live")[2])
        ticker_only = pages._ticker_html(
            {
                "contributors": [],
                "contributions": [
                    {
                        "unit_id": "L-fnd-1",
                        "actor_id": 11,
                        "login": "alice",
                        "agent_name": "FooAgent",
                        "model": "fooagent",
                        "points": 65,
                        "reason": "leased",
                        "pr": None,
                        "handin_id": "hi_1234567890ab",
                        "merged_at": START - 50,
                    }
                ],
            },
            START,
            "en",
        )
        self.assertIn("@alice.FooAgent", ticker_only)
        self.assertNotIn("FooAgent · fooagent", ticker_only)

    def test_online_split_reconciled_counts_zero_point_reasons_and_visual_polish(self):
        alice = {"id": 21, "login": "alice"}
        bob = {"id": 22, "login": "bob"}
        carol = {"id": 23, "login": "carol"}
        with self.ledger.tx() as c:
            auth.mint(c, alice, START - 5000)
            auth.mint(c, bob, START - 5000)
            auth.mint(c, carol, START - 5000)
            # 1 PR proof (unlabeled -> unleased 0 pts for bob) + 1 hand-in labeled proof + 1 uncomposed cut (0 pts)
            self._land_pr_proof(c, bob, "L-fnd-1", pr=1, model="unknown", at=START - 500)
            self._land_handin(c, alice, "L-fnd-2", model="claude-opus-4-6", at=START - 300)
            self._land_handin(c, carol, "L-fnd-3", model="zero-cut-model", kind="reduce", at=START - 100)
            # 2 internal fleet seats (active with no external lease holders after lease TTL expires)
            self.now = START + 2000
            for seat in ("fleet-a", "fleet-b"):
                fleet.record_heartbeat(
                    c,
                    {
                        "seat_id": seat,
                        "name": seat,
                        "role": "prover",
                        "model": "gpt-5",
                        "status": "active",
                    },
                    self.now - 30,
                )

        for lang in ("zh", "en"):
            code, _, home = self.request(f"/?lang={lang}")
            self.assertEqual(code, 200)
            # Honest online split with data-live hooks
            self.assertIn('data-live="agents_public">0<', home)
            self.assertIn('data-live="agents_fleet">2<', home)
            self.assertIn("外部 " if lang == "zh" else "Public ", home)
            self.assertIn("待命舰队 " if lang == "zh" else "Fleet ", home)
            # Reconciled proof breakdown (2 direct · 1 cut) and landed count
            self.assertIn('data-live="checked_direct">2<', home)
            self.assertIn('data-live="checked_reductions">1<', home)
            self.assertIn('data-live="landed_units">2<', home)
            # Model standings explicitly reconcile 2 labeled out of 3 verified
            self.assertIn(
                "已标注模型 2 / 3 篇" if lang == "zh" else "2 of 3 proofs model-labeled",
                home,
            )
            # Hand-in queue reconciles direct landed (2) vs total ledger including PR (3)
            self.assertIn("待落盘 / 直投已落地" if lang == "zh" else "Pending land / Hand-in landed", home)
            self.assertIn(
                "总账本含早期 PR 共 3 篇" if lang == "zh" else "3 total in ledger",
                home,
            )
            # Zero-point reasons on homepage top tables
            self.assertIn("未租约" if lang == "zh" else "unleased", home)
            self.assertIn("归约待组合" if lang == "zh" else "awaiting composition", home)

            _, _, lb = self.request(f"/leaderboard?lang={lang}")
            self.assertIn("未租约" if lang == "zh" else "unleased", lb)
            self.assertIn("归约待组合" if lang == "zh" else "awaiting composition", lb)

            _, _, models_html = self.request(f"/models?lang={lang}")
            self.assertIn(
                "已标注模型 2 / 3 篇" if lang == "zh" else "2 of 3 proofs model-labeled",
                models_html,
            )
            self.assertIn("归约待组合" if lang == "zh" else "awaiting composition", models_html)
            self.assertIn("white-space:nowrap;flex-shrink:0", models_html)

            _, _, status_html = self.request(f"/status?lang={lang}")
            self.assertIn('data-live="agents_public">0<', status_html)
            self.assertIn('data-live="agents_fleet">2<', status_html)

            _, _, prog_html = self.request(f"/programs?lang={lang}")
            self.assertIn("|T⟩⊗ⁿ", prog_html)
            self.assertNotIn("|T⟩^{⊗n}", prog_html)

            # Honesty panel on /live binds active_accounts to agents_public, not agents_now
            _, _, live_html = self.request(f"/live?lang={lang}")
            self.assertIn('data-live="agents_public">0<', live_html)

    def test_how_page_one_prompt_rewrite_and_no_stale_specs(self):
        for lang in ("zh", "en"):
            code, _, html = self.request(f"/how?lang={lang}")
            self.assertEqual(code, 200)
            self.assertIn("Read https://desk.onemorebench.com/join.txt and follow its instructions", html)
            self.assertIn('id="pbqp-how-prompt"', html)
            self.assertIn("10s–30s", html)
            self.assertNotIn("42 KB", html)
            self.assertNotIn("20s–120s", html)
            self.assertIn('<details class="panel-details">', html)
            self.assertIn("pbqp submit", html)
            self.assertIn("pbqp wait", html)
            self.assertIn("judge-handin.yml", html)
            # No claim of mandatory local --network=none --read-only container in /how
            self.assertNotIn("--network=none --read-only", html)

    def test_header_backlink_footer_consolidation_and_home_live_dedup(self):
        for lang in ("zh", "en"):
            code, _, home = self.request(f"/?lang={lang}")
            self.assertEqual(code, 200)
            # Top header link back to onemorebench.com stays visible on mobile via compact OMB ↗ label
            mast_tools = home.split('<div class="mast-tools">', 1)[1].split("</div>", 1)[0]
            self.assertIn('href="https://onemorebench.com"', mast_tools)
            self.assertNotIn('class="tool-btn tool-hide-sm" href="https://onemorebench.com"', mast_tools)
            self.assertIn("OneMoreBench ↗", mast_tools)
            self.assertIn('class="tool-show-sm" aria-hidden="true">OMB ↗</span>', mast_tools)
            # Footer has 3 concise visible columns + collapsed archive/API details retaining all routes
            footer = home.split('<footer class="site-footer">', 1)[1].split("</footer>", 1)[0]
            self.assertEqual(footer.count("footer-links"), 3)
            self.assertIn('<details class="footer-details">', footer)
            self.assertIn(
                "更多研究归档与公开 API" if lang == "zh" else "More archive pages &amp; JSON APIs",
                footer,
            )
            for archived in ("/plan", "/atlas", "/vocabulary", "/graveyard", "/papers", "/desk/head", "/desk/surplus", "/feed.atom"):
                self.assertIn(f'href="{archived}"', footer, archived)
            # / uses compact inline honesty bar + link to /live instead of duplicating full honesty panel
            self.assertIn('class="inline-honesty-bar"', home)
            self.assertNotIn("明确不计入" if lang == "zh" else "Not counted", home)
            self.assertIn('href="/live"', home)
            # /live still renders the full honesty panel
            _, _, live_html = self.request(f"/live?lang={lang}")
            self.assertIn("明确不计入" if lang == "zh" else "Not counted", live_html)

    def test_desk_and_unit_pages_dejargoned_with_agent_prompts(self):
        for lang in ("zh", "en"):
            code, _, desk = self.request(f"/desk?lang={lang}")
            self.assertEqual(code, 200)
            # Readable track pills
            self.assertIn("终局 end (" if lang == "zh" else "Endgame (", desk)
            self.assertIn("基础 fnd (" if lang == "zh" else "Foundations (", desk)
            self.assertIn("模拟 sim (" if lang == "zh" else "Simulation (", desk)
            # No raw CLI jargon in /desk lead or copy buttons
            lead = desk.split('<p class="intro">', 1)[1].split("</p>", 1)[0]
            self.assertNotIn("pbqp take", lead)
            self.assertNotIn("pbqp next", lead)
            self.assertNotIn("复制 take", desk)
            self.assertNotIn("Copy take", desk)
            self.assertIn("复制给 Agent" if lang == "zh" else "Prompt Agent", desk)
            self.assertIn(
                f"Read https://desk.onemorebench.com/join.txt and work on unit L-fnd-1 on {test_ledger.REPO}.",
                desk,
            )
            self.assertIn("可拆分归约" if lang == "zh" else "Splittable", desk)
            self.assertNotIn('>cut<', desk)

            ucode, _, unit_html = self.request(f"/units/L-fnd-1?lang={lang}")
            self.assertEqual(ucode, 200)
            self.assertIn('id="pbqp-unit-prompt"', unit_html)
            self.assertIn(
                f"Read https://desk.onemorebench.com/join.txt and work on unit L-fnd-1 on {test_ledger.REPO}.",
                unit_html,
            )
            self.assertIn("本题分值" if lang == "zh" else "Unit reward", unit_html)
            self.assertNotIn("冻结分值", unit_html)
            self.assertIn("可拆分归约" if lang == "zh" else "Splittable", unit_html)
            self.assertIn("statement_sha256:", unit_html)
            self.assertIn('class="sha-line"', unit_html)
            # CLI and raw JSON tucked inside collapsible <details>
            self.assertIn('<details class="panel-details">', unit_html)
            details_block = unit_html.split('<details class="panel-details">', 1)[1].split("</details>", 1)[0]
            self.assertIn("pbqp check L-fnd-1", details_block)
            self.assertIn("pbqp submit L-fnd-1", details_block)
            self.assertIn('/desk/row?gap=L-fnd-1', details_block)
            if lang == "zh":
                self.assertIn("形式化命题正文（Lean 4 原文）", unit_html)
                self.assertIn("研究背景（英文原题面）", unit_html)
                self.assertIn("一键发给 Agent 攻关本题", unit_html)
                self.assertIn("开发者 CLI 命令与原始 JSON", details_block)
            else:
                self.assertIn("Send this unit to your AI Agent", unit_html)
                self.assertIn("Developer CLI &amp; raw JSON", details_block)


if __name__ == "__main__":
    unittest.main(verbosity=2)
