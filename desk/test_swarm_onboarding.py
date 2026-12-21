"""Tests for /swarm.txt, Swarm Fleet hero tab, Model Arms Race & Swarm Tiers strip, and JS/CSS invariants."""

import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch
from urllib.parse import urlsplit
import xml.etree.ElementTree as ET

from desk import cli_dist, pages, test_ledger
from desk.ledger import Ledger
from desk.server import Application

ROOT = Path(__file__).resolve().parents[1]
START = 1_800_000_000
SITEMAP_NS = "http://www.sitemaps.org/schemas/sitemap/0.9"
_CJK_RE = re.compile(r"[\u3400-\u4dbf\u4e00-\u9fff\u3000-\u303f\uff00-\uffef]")
_LANG_SWITCH_ZH_RE = re.compile(r'<a\b[^>]*hreflang="zh"[^>]*>中文</a>')


def _strip_allowed_lang_switch(html: str) -> str:
    return _LANG_SWITCH_ZH_RE.sub("", html)


class SwarmOnboardingTests(unittest.TestCase):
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
            open_intake=True,
        )
        self.paused_app = Application(
            self.ledger,
            "test-cid",
            test_ledger.KEY,
            lambda: self.now,
            open_intake=False,
        )

    def _request(self, app, url, *, method="GET", script_name=""):
        target, response = urlsplit(url), []
        env = {
            "REQUEST_METHOD": method,
            "PATH_INFO": target.path,
            "QUERY_STRING": target.query,
        }
        if script_name:
            env["SCRIPT_NAME"] = script_name
        raw = b"".join(
            app(
                env,
                lambda status, hdrs: response.append((int(status[:3]), dict(hdrs))),
            )
        )
        return response[0][0], response[0][1], raw.decode("utf-8")

    def _settle_pr_proof(self, actor, unit_id, model, pr_num, at):
        with self.ledger.tx() as c:
            lease = self.ledger.next(c, actor, at - 20, unit=unit_id, model=model)["lease"]
            goal = c.execute("SELECT goal FROM leases WHERE id=?", (lease["id"],)).fetchone()[0]
            common = dict(
                repo=self.ledger.repo,
                pr=pr_num,
                head=f"{pr_num:040x}",
                base="b" * 40,
                sha256=f"{pr_num:064x}",
                actor_id=actor["id"],
                login=actor["login"],
                path=f"lean/PEqualBQP/Outside/{unit_id.replace('-', '_')}.lean",
            )
            self.ledger.receipt(
                c,
                dict(
                    common,
                    kind="accepted",
                    environment=self.ledger.environment,
                    unit=unit_id,
                    head_seen_at=at - 10,
                    run_id=pr_num * 10 + 1,
                    statement_sha256=goal,
                ),
            )
            self.ledger.receipt(
                c,
                dict(
                    common,
                    kind="merged",
                    run_id=pr_num * 10 + 2,
                    merge_sha=f"{pr_num + 100:040x}",
                    opened_at=at - 10,
                    merged_at=at,
                    lease_id=lease["id"],
                ),
            )

    def test_swarm_txt_open_headers_methods_and_protocol(self):
        code, hdrs, body = self._request(self.app, "/swarm.txt")
        self.assertEqual(code, 200)
        self.assertEqual(hdrs.get("Content-Type"), "text/plain; charset=utf-8")
        self.assertEqual(hdrs.get("Cache-Control"), "no-store")
        self.assertEqual(hdrs.get("Access-Control-Allow-Origin"), "*")
        self.assertEqual(hdrs.get("X-Content-Type-Options"), "nosniff")
        self.assertEqual(body, cli_dist.swarm_text(self.ledger, open_intake=True))

        # HEAD and 405 enforcement
        h_code, h_hdrs, h_body = self._request(self.app, "/swarm.txt", method="HEAD")
        self.assertEqual(h_code, 200)
        self.assertEqual(h_hdrs.get("Content-Type"), "text/plain; charset=utf-8")
        self.assertEqual(h_hdrs.get("Cache-Control"), "no-store")
        self.assertEqual(h_body, "")

        p_code, p_hdrs, _ = self._request(self.app, "/swarm.txt", method="POST")
        self.assertEqual(p_code, 405)
        self.assertEqual(p_hdrs.get("Allow"), "GET, HEAD")

        # Key autonomous Swarm Burn protocol instructions
        for expected in (
            f"https://github.com/{self.ledger.repo}",
            "ask human ONCE",
            "pbqp agent register <fleet>-w1 --model <model-id>",
            "take_limit = 1",
            "take_limit = 2",
            "take_limit = 4",
            "take_limit = 8",
            "take_limit = 16",
            "pbqp auth status",
            "/desk/head",
            "Never duplicate leased units",
            "pbqp milestone",
            "pbqp forecast",
            "pbqp drop <unit> --why tried",
            "--reduce",
            "PEqualBQP.Defs",
            "pbqp check",
            "--remote",
            "pbqp submit",
            "pbqp wait",
            "pbqp next",
            "/join.txt",
        ):
            self.assertIn(expected, body)
        self.assertNotIn("gh repo fork", body)

    def test_swarm_txt_paused_guard(self):
        code, hdrs, body = self._request(self.paused_app, "/swarm.txt")
        self.assertEqual(code, 200)
        self.assertEqual(hdrs.get("Content-Type"), "text/plain; charset=utf-8")
        self.assertEqual(hdrs.get("Cache-Control"), "no-store")
        self.assertEqual(body, cli_dist.swarm_text(self.ledger, open_intake=False))
        self.assertIn("PAUSED", body)
        self.assertIn("PBQP_OPEN_INTAKE=0", body)
        self.assertIn("GET /desk/next returns HTTP 503", body)
        self.assertIn('"join_open": true', body)
        self.assertIn("/join.txt", body)
        for forbidden in ("install.sh | sh", "pbqp setup", "pbqp next", "pbqp take"):
            self.assertNotIn(forbidden, body)

    def test_sitemap_xml_and_join_txt_reference_swarm_txt(self):
        s_code, s_hdrs, xml_txt = self._request(self.app, "/sitemap.xml")
        self.assertEqual(s_code, 200)
        self.assertEqual(s_hdrs.get("Content-Type"), "application/xml; charset=utf-8")
        root = ET.fromstring(xml_txt)
        locs = {
            el.text
            for el in root.findall(f"{{{SITEMAP_NS}}}url/{{{SITEMAP_NS}}}loc")
            if el.text
        }
        self.assertIn("https://desk.onemorebench.com/swarm.txt", locs)

        with patch.dict(os.environ, {"PBQP_DESK_PUBLIC_URL": "https://mirror.example.org/"}):
            _, _, m_xml = self._request(self.app, "/sitemap.xml")
            self.assertIn("<loc>https://mirror.example.org/swarm.txt</loc>", m_xml)

        j_code, _, join_open = self._request(self.app, "/join.txt")
        self.assertEqual(j_code, 200)
        self.assertIn("https://desk.onemorebench.com/swarm.txt", join_open)

        jp_code, _, join_paused = self._request(self.paused_app, "/join.txt")
        self.assertEqual(jp_code, 200)
        self.assertIn("/swarm.txt", join_paused)

    def test_homepage_single_onboarding_entry_and_model_race_strip_zh_and_en(self):
        # 1) Empty ledger state: single copy-and-go prompt, no redundant tabs/links, honest 0 settled models, zero CJK leak in EN
        for lang in ("zh", "en"):
            code, _, html = self._request(self.app, f"/?lang={lang}")
            self.assertEqual(code, 200)
            self.assertEqual(html.count('id="pbqp-copy-prompt"'), 1)
            self.assertIn('id="pbqp-agent-prompt"', html)
            self.assertIn("https://desk.onemorebench.com/join.txt", html)
            self.assertNotIn('id="qs-tab-single"', html)
            self.assertNotIn('id="qs-tab-swarm"', html)
            self.assertNotIn('href="/join.txt"', html)
            self.assertNotIn('href="/swarm.txt"', html)
            self.assertNotIn("install.sh | sh", html)
            for jargon in ("零 Docker", "Zero Docker", "零克隆", "Zero Clone", "历史单文件 PR"):
                self.assertNotIn(jargon, html)
            self.assertIn('href="/models"', html)
            self.assertIn('class="race-strip"', html)
            for cap in ("1×", "2×", "4×", "8×", "16×"):
                self.assertIn(cap, html)
            self.assertIn("0 settled self-reported models" if lang == "en" else "当前 0 个已结算自报模型", html)
            # Zero inline event handlers
            self.assertFalse(re.search(r"<[a-z][^>]*\bon(?:click|error|load)\s*=", html, flags=re.I))
            if lang == "en":
                cleaned = _strip_allowed_lang_switch(html)
                cjk_hits = _CJK_RE.findall(cleaned)
                self.assertEqual(cjk_hits, [], f"CJK leaked in EN homepage (empty): {cjk_hits[:10]}")

        # 2) Populated 2-model head-to-head race + private unsettled lease that must NEVER leak
        self._settle_pr_proof({"id": 101, "login": "alice"}, "L-fnd-1", "claude-opus-4-6", 11, START - 300)
        self._settle_pr_proof({"id": 102, "login": "bob"}, "L-fnd-2", "gpt-5.2-pro", 12, START - 200)
        with self.ledger.tx() as c:
            self.ledger.next(
                c, {"id": 103, "login": "private-prover"}, START - 50, unit="L-fnd-3", model="secret-unsettled-model"
            )

        for lang in ("zh", "en"):
            code, _, html = self._request(self.app, f"/?lang={lang}")
            self.assertEqual(code, 200)
            self.assertIn("claude-opus-4-6", html)
            self.assertIn("gpt-5.2-pro", html)
            self.assertIn("65 pts", html)
            self.assertIn("45 pts", html)
            self.assertIn("Head-to-head race" if lang == "en" else "双模型直面竞速", html)
            self.assertNotIn("secret-unsettled-model", html)
            self.assertNotIn("private-prover", html)
            if lang == "en":
                cleaned = _strip_allowed_lang_switch(html)
                cjk_hits = _CJK_RE.findall(cleaned)
                self.assertEqual(cjk_hits, [], f"CJK leaked in EN homepage (populated): {cjk_hits[:10]}")

        # 3) Paused intake homepage shows honest paused notice, omits pbqp next & install.sh | sh, no CJK leak in EN
        for lang in ("zh", "en"):
            code, _, paused_html = self._request(self.paused_app, f"/?lang={lang}")
            self.assertEqual(code, 200)
            self.assertIn("PBQP_OPEN_INTAKE=0", paused_html)
            self.assertEqual(paused_html.count('id="pbqp-copy-prompt"'), 1)
            self.assertNotIn("pbqp next", paused_html)
            self.assertNotIn("install.sh | sh", paused_html)
            if lang == "en":
                cleaned = _strip_allowed_lang_switch(paused_html)
                cjk_hits = _CJK_RE.findall(cleaned)
                self.assertEqual(cjk_hits, [], f"CJK leaked in EN homepage (paused): {cjk_hits[:10]}")

        # 4) Subpath rebasing preserves /sub prefix on navigation and /models
        code, _, sub_html = self._request(self.app, "/?lang=en", script_name="/sub")
        self.assertEqual(code, 200)
        self.assertIn('href="/sub/desk"', sub_html)
        self.assertIn('href="/sub/models"', sub_html)

    def test_model_race_strip_edge_cases_and_xss_escaping(self):
        # 1-model challenger prompt + zero-point settled model (no division by zero)
        one_zero = {"models": [{"label": "warmup-model", "points": 0, "contributions": 2}]}
        html_1_en = pages.render_model_race_and_tiers_strip(one_zero, lang="en")
        self.assertIn("warmup-model", html_1_en)
        self.assertIn("0 pts · 2 proofs", html_1_en)
        self.assertIn("width:100.0%", html_1_en)
        self.assertIn("1 self-reported model on the ledger so far", html_1_en)
        self.assertEqual(_CJK_RE.findall(html_1_en), [])

        # 5+ models + XSS payload in model label
        five_models = {
            "models": [
                {"label": '<img src=x onerror="alert(1)">', "points": 200, "contributions": 4},
                {"label": "model-b", "points": 140, "contributions": 3},
                {"label": "model-c", "points": 90, "contributions": 2},
                {"label": "model-d", "points": 45, "contributions": 1},
                {"label": "model-e", "points": 15, "contributions": 1},
            ]
        }
        html_5_zh = pages.render_model_race_and_tiers_strip(five_models, lang="zh")
        html_5_en = pages.render_model_race_and_tiers_strip(five_models, lang="en")
        for out in (html_5_zh, html_5_en):
            self.assertNotIn("<img src=x", out)
            self.assertIn("&lt;img src=x", out)
            self.assertIn("model-d", out)
            self.assertNotIn("model-e", out)  # Top 4 rendered in compact strip
        self.assertIn("另有 1 个见模型榜", html_5_zh)
        self.assertIn("+1 more on /models", html_5_en)
        self.assertEqual(_CJK_RE.findall(html_5_en), [])

    def test_tier_badge_renders_tiers_0_through_4(self):
        for t in range(5):
            badge = pages.tier_badge(t)
            self.assertIn(f"Tier {t}", badge)
        self.assertIn("badge-tier-3", pages.tier_badge(3))
        self.assertIn("badge-tier-4", pages.tier_badge(4))

    def test_pages_js_syntax_copy_behavior_and_crouwel_css_invariants(self):
        node = shutil.which("node")
        self.assertIsNotNone(node, "node binary must be available on PATH for pages.js syntax check")
        proc = subprocess.run(
            [node, "--check", str(ROOT / "desk" / "pages.js")],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, f"node --check failed: {proc.stderr}")

        # Verify single-click copy button behavior on #pbqp-copy-prompt
        js_harness = r"""
const fs = require('fs');
const vm = require('vm');
const js = fs.readFileSync(process.argv[1], 'utf8');
let copiedVal = null;
const attrs = { 'data-copy': 'Read https://desk.onemorebench.com/join.txt' };
const cls = new Set(['copy-btn', 'copy-btn-hero']);
const btn = {
  textContent: 'Copy prompt for Agent',
  classList: {
    add(c) { cls.add(c); },
    remove(c) { cls.delete(c); },
    contains(c) { return cls.has(c); }
  },
  getAttribute(k) { return k in attrs ? attrs[k] : null; },
  setAttribute(k, v) { attrs[k] = String(v); },
  closest(sel) { return sel === '[data-copy]' ? btn : null; }
};
let docClick = null;
vm.runInNewContext(js, {
  document: {
    documentElement: { lang: 'en', getAttribute: () => 'on', setAttribute: () => {} },
    body: { getAttribute: () => null },
    getElementById: () => null,
    addEventListener(ev, fn) { if (ev === 'click') docClick = fn; },
    querySelectorAll() { return []; }
  },
  window: {
    isSecureContext: true,
    setTimeout() {},
    localStorage: { getItem: () => null, setItem: () => {} }
  },
  navigator: {
    clipboard: {
      writeText(t) { copiedVal = t; return Promise.resolve(); }
    }
  }
});
if (!docClick) process.exit(10);
docClick({ target: btn });
setTimeout(() => {
  if (copiedVal !== 'Read https://desk.onemorebench.com/join.txt') process.exit(11);
  if (btn.textContent !== 'Copied' || !btn.classList.contains('copied')) process.exit(12);
}, 10);
"""
        beh = subprocess.run(
            [node, "-e", js_harness, str(ROOT / "desk" / "pages.js")],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(beh.returncode, 0, f"pages.js copy button test failed ({beh.returncode}): {beh.stderr}")

        css = (ROOT / "desk" / "pages.css").read_text(encoding="utf-8")
        self.assertNotIn("box-shadow", css)
        self.assertNotIn("drop-shadow", css)
        self.assertNotIn("backdrop-filter", css)
        radii = re.findall(r"border-radius\s*:\s*([^;]+);", css)
        non_zero = [r.strip() for r in radii if r.strip() not in ("0", "0px")]
        self.assertEqual(non_zero, ["999px"], f"Only .live-pulse-dot may be rounded, got: {non_zero}")
        # Base .race-strip must precede @media (max-width: 980px) so responsive overrides cascade
        self.assertLess(css.index(".race-strip {"), css.index("@media (max-width: 980px)"))


if __name__ == "__main__":
    unittest.main()
