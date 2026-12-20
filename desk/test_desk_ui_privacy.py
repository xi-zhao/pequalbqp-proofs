"""Regression tests for Desk layout wrapping, avatar fallback, 30s live poll, plan copy, verified answers, and hide_login redaction."""

import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from urllib.parse import urlsplit

from desk import auth, content, forecasts, handins, test_ledger
from desk.server import Application

ROOT = Path(__file__).resolve().parents[1]
START = 1_800_000_000


def _proof_src(unit_id, header=None):
    mod = unit_id.replace("-", "_")
    prefix = f"-- PBQP {header}\n" if header else ""
    return f"{prefix}import PEqualBQP.Defs\n\ntheorem PEqualBQP.Outside.{mod} : True := trivial\n"


class DeskUiPrivacyRegressionTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.now = START
        self.units = json.loads((ROOT / "units" / "season-1.json").read_text(encoding="utf-8"))["units"]
        self.ledger = test_ledger.Ledger(
            self.tmp / "desk.sqlite",
            self.units,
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
        env = {
            "REQUEST_METHOD": "GET",
            "PATH_INFO": target.path,
            "QUERY_STRING": target.query,
        }
        raw = b"".join(
            self.app(
                env,
                lambda status, hdrs: response.append((int(status[:3]), dict(hdrs))),
            )
        )
        return response[0][0], response[0][1], raw.decode("utf-8")

    def _land_direct_handin(self, c, actor, unit_id, ts, *, header=None, commit_sha="a" * 40):
        lease = self.ledger.next(c, actor, ts - 20, unit=unit_id, another=True, model="claude-4")["lease"]
        src = _proof_src(unit_id, header=header)
        sub, _ = handins.submit(
            c, self.ledger, actor, {"lease": lease["id"], "unit": unit_id, "content": src}, ts - 15
        )
        claimed = handins.claim(c, self.ledger, {"worker_id": "judge-1"}, ts - 10)["handin"]
        handins.verdict(
            c,
            self.ledger,
            {
                "handin_id": sub["id"],
                "claim_token": claimed["claim_token"],
                "status": "accepted",
                "verdict": {
                    "schema": "pbqp-verdict/1",
                    "verdict": "accepted",
                    "kind": "check",
                    "proof_sha256": claimed["proof_sha256"],
                    "statement_sha256": claimed["statement_sha256"],
                },
            },
            ts - 5,
        )
        handins.verdict(
            c,
            self.ledger,
            {
                "handin_id": sub["id"],
                "status": "landed",
                "landed_commit_sha": commit_sha,
                "landed_at": ts,
            },
            ts,
        )
        return sub

    def _land_warmup_proofs(self, c, actor):
        self._land_direct_handin(c, actor, "L-fnd-1", START - 900, commit_sha="1" * 40)
        self._land_direct_handin(c, actor, "L-fnd-2", START - 800, commit_sha="2" * 40)

    def test_hide_login_redacted_across_public_json_and_static_shards(self):
        alice = {"id": 11, "login": "alice", "agent_name": "a1"}
        bob = {"id": 81234562, "login": "bob-secret-gh", "agent_name": "b1"}
        carol = {"id": 81234563, "login": "carol-anon-gh", "agent_name": "c1"}
        dave = {"id": 81234564, "login": "dave-surplus-gh", "agent_name": "d1"}
        with self.ledger.tx() as c:
            for actor in (alice, bob, carol, dave):
                auth.mint(c, actor, START - 10_000)
            c.execute(
                "INSERT INTO identity_prefs(actor_id, display_name, hide_login, updated_at) VALUES (?,?,?,?)",
                (alice["id"], "alice_prime", 0, START - 9000),
            )
            c.execute(
                "INSERT INTO identity_prefs(actor_id, display_name, hide_login, updated_at) VALUES (?,?,?,?)",
                (bob["id"], "shadow_owl", 1, START - 9000),
            )
            c.execute(
                "INSERT INTO identity_prefs(actor_id, display_name, hide_login, updated_at) VALUES (?,?,?,?)",
                (carol["id"], None, 1, START - 9000),
            )
            c.execute(
                "INSERT INTO identity_prefs(actor_id, display_name, hide_login, updated_at) VALUES (?,?,?,?)",
                (dave["id"], "surplus_fox", 1, START - 9000),
            )

            self._land_direct_handin(c, alice, "L-fnd-1", START - 600, commit_sha="1" * 40)
            self._land_direct_handin(c, bob, "L-fnd-2", START - 300, commit_sha="2" * 40)
            self._land_direct_handin(c, carol, "L-fnd-3", START - 100, commit_sha="3" * 40)

            forecasts.record(c, bob, START - 200, 42)
            forecasts.record(c, carol, START - 150, 58)

            stmt_f1 = self.ledger.units["L-fnd-1"]["statement"]
            self.ledger.receipt(
                c,
                {
                    "repo": test_ledger.REPO,
                    "pr": 88,
                    "head": "88" * 20,
                    "base": "0" * 40,
                    "actor_id": dave["id"],
                    "login": dave["login"],
                    "path": "lean/PEqualBQP/Outside/L_fnd_1.lean",
                    "sha256": "d" * 64,
                    "kind": "accepted",
                    "environment": self.ledger.environment,
                    "unit": "L-fnd-1",
                    "run_id": 8801,
                    "head_seen_at": START - 50,
                    "statement_sha256": test_ledger.digest(stmt_f1),
                },
            )

        hidden_logins = ("bob-secret-gh", "carol-anon-gh", "dave-surplus-gh")
        hidden_raw_ids = (str(bob["id"]), str(carol["id"]), str(dave["id"]))

        json_routes = (
            "/desk/head",
            "/desk/handins",
            "/desk/leaderboard",
            "/desk/live.json",
            "/desk/surplus",
            "/desk/leaderboard/windowed?window=all",
            "/desk/leaderboard/windowed?window=1h",
            "/desk/board?window=all",
            "/desk/board?window=1h",
            "/desk/data/head.json",
        )
        for route in json_routes:
            with self.subTest(route=route):
                code, _, body = self.request(route)
                self.assertEqual(code, 200)
                for secret_login in hidden_logins:
                    self.assertNotIn(secret_login, body)
                for raw_id in hidden_raw_ids:
                    self.assertNotIn(raw_id, body)

        head = json.loads(self.request("/desk/head")[2])
        by_unit = {r["unit_id"]: r for r in head["just_in"]}
        self.assertEqual(by_unit["L-fnd-1"]["login"], "alice")
        self.assertEqual(by_unit["L-fnd-1"]["public_name"], "alice_prime")
        self.assertEqual(by_unit["L-fnd-2"]["public_name"], "shadow_owl")
        self.assertIsNone(by_unit["L-fnd-2"]["login"])
        self.assertEqual(by_unit["L-fnd-3"]["public_name"], "withheld")
        self.assertIsNone(by_unit["L-fnd-3"]["login"])

        surplus = json.loads(self.request("/desk/surplus")[2])
        self.assertEqual(surplus["count"], 1)
        self.assertEqual(surplus["surplus"][0]["public_name"], "surplus_fox")
        self.assertNotEqual(surplus["surplus"][0]["login"], "dave-surplus-gh")
        self.assertLess(surplus["surplus"][0]["actor_id"], 0)
        self.assertNotEqual(surplus["surplus"][0]["actor_id"], dave["id"])

        board = json.loads(self.request("/desk/leaderboard")[2])
        bob_board = next(x for x in board["contributors"] if x.get("display_name") == "shadow_owl")
        self.assertIsInstance(bob_board["actor_id"], int)
        self.assertLess(bob_board["actor_id"], 0)
        self.assertGreaterEqual(bob_board["actor_id"], -(1 << 52))
        self.assertIsNone(bob_board["login"])
        bob_contrib = next(x for x in board["contributions"] if x["unit_id"] == "L-fnd-2")
        self.assertEqual(bob_contrib["actor_id"], bob_board["actor_id"])
        bob_fc = next(x for x in board["forecasts"] if x["percent"] == 42)
        self.assertEqual(bob_fc["actor_id"], bob_board["actor_id"])

        handins_view = json.loads(self.request("/desk/handins")[2])
        bob_hi = next(x for x in handins_view["recent"] if x["unit_id"] == "L-fnd-2")
        self.assertEqual(bob_hi["actor_id"], bob_board["actor_id"])
        self.assertIsNone(bob_hi["login"])

        win = json.loads(self.request("/desk/leaderboard/windowed?window=all")[2])
        alice_w = next(x for x in win["contributors"] if x["actor_id"] == alice["id"])
        self.assertEqual(alice_w["login"], "alice")
        bob_w = next(x for x in win["contributors"] if x["public_name"] == "shadow_owl")
        self.assertEqual(bob_w["actor_id"], bob_board["actor_id"])
        self.assertEqual(bob_w["tier"], 1)
        self.assertIsNone(bob_w["login"])

        export_head = json.loads(self.request("/desk/data/head.json")[2])
        for key, rel in export_head["files"].items():
            with self.subTest(shard=key):
                scode, _, sbody = self.request(f"/desk/data/{rel}")
                self.assertEqual(scode, 200)
                for secret_login in hidden_logins:
                    self.assertNotIn(secret_login, sbody)
                for raw_id in hidden_raw_ids:
                    self.assertNotIn(raw_id, sbody)

        for html_route in (
            "/units/L-fnd-1",
            "/leaderboard",
            "/contributors",
            "/feed",
            "/calendar",
            "/calendar?day=2027-01-15",
            "/search?q=surplus",
            "/notes/note-1-gate-circuit-unitarity",
        ):
            with self.subTest(html_route=html_route):
                hcode, _, html = self.request(html_route)
                self.assertEqual(hcode, 200)
                for secret_login in hidden_logins:
                    self.assertNotIn(secret_login, html)
                for raw_id in hidden_raw_ids:
                    self.assertNotIn(raw_id, html)
                if html_route == "/leaderboard":
                    self.assertIn("Tier 1", html)
                if html_route in (
                    "/feed",
                    "/calendar",
                    "/calendar?day=2027-01-15",
                    "/search?q=surplus",
                    "/notes/note-1-gate-circuit-unitarity",
                ):
                    self.assertIn("surplus_fox", html)
                    self.assertNotIn("@surplus_fox", html)

    def test_direct_handin_verified_answer_for_value_and_search_units(self):
        alice = {"id": 21, "login": "alice", "agent_name": "a1"}
        with self.ledger.tx() as c:
            auth.mint(c, alice, START - 10_000)
            self._land_warmup_proofs(c, alice)
            hi_val = self._land_direct_handin(
                c, alice, "L-deq-4", START - 200, header="value 7", commit_sha="4" * 40
            )
            hi_search = self._land_direct_handin(
                c, alice, "L-deq-8", START - 100, header="exhausted", commit_sha="8" * 40
            )

        code_val, _, raw_val = self.request("/desk/row?gap=L-deq-4")
        self.assertEqual(code_val, 200)
        row_val = json.loads(raw_val)
        self.assertIn("verified_answer", row_val)
        self.assertEqual(row_val["verified_answer"]["claim"], "value 7")
        self.assertIsNone(row_val["verified_answer"]["pr"])
        self.assertEqual(row_val["verified_answer"]["handin_id"], hi_val["id"])

        code_srch, _, raw_srch = self.request("/desk/row?gap=L-deq-8")
        self.assertEqual(code_srch, 200)
        row_srch = json.loads(raw_srch)
        self.assertEqual(row_srch["verified_answer"]["claim"], "exhausted")
        self.assertIsNone(row_srch["verified_answer"]["pr"])
        self.assertEqual(row_srch["verified_answer"]["handin_id"], hi_search["id"])

        for uid, claim in (("L-deq-4", "value 7"), ("L-deq-8", "exhausted")):
            ucode, _, uhtml = self.request(f"/units/{uid}?lang=en")
            self.assertEqual(ucode, 200)
            self.assertIn(claim, uhtml)
            self.assertNotIn("PR #None", uhtml)
            self.assertNotIn("/pull/None", uhtml)

    def test_plan_copy_and_unit_wait_hint(self):
        notes = content.load_strategy_notes(ROOT)
        by_track = {n["track"]: n for n in notes}
        self.assertNotIn("L-end-4/5/6", by_track["end"]["summary_zh"])
        self.assertNotIn("L-end-4/5/6", by_track["end"]["summary_en"])
        self.assertNotIn("L-end-4 已合入", by_track["end"]["summary_zh"])
        self.assertNotIn("L-end-4 is landed", by_track["end"]["summary_en"])
        self.assertIn("L-end-4", by_track["end"]["summary_zh"])
        self.assertIn("L-end-5/6", by_track["end"]["summary_zh"])
        self.assertNotEqual(by_track["fnd"]["priority"], "DONE")
        self.assertNotIn("11 题中已合入 7 题", by_track["fnd"]["summary_zh"])
        self.assertNotIn("7 of 11", by_track["fnd"]["summary_en"])

        for lang in ("zh", "en"):
            pcode, _, plan_html = self.request(f"/plan?lang={lang}")
            self.assertEqual(pcode, 200)
            self.assertNotIn("L-end-4/5/6", plan_html)
            self.assertNotIn(">DONE<", plan_html)

        ucode, _, uhtml = self.request("/units/L-fnd-1")
        self.assertEqual(ucode, 200)
        self.assertIn("pbqp wait --handin &lt;id&gt;", uhtml)
        self.assertNotRegex(uhtml, r"pbqp wait(?:\n|</code>)")

    def test_mobile_and_desktop_wrap_css_and_classes(self):
        css = (ROOT / "desk" / "pages.css").read_text(encoding="utf-8")
        self.assertRegex(css, r"\.page-head\s*>\s*div\s*\{[^}]*min-width:\s*0")
        self.assertRegex(css, r"\.page-head-title\s+h1\s*\{[^}]*overflow-wrap:\s*anywhere")
        self.assertRegex(css, r"\.step-body\s*\{[^}]*min-width:\s*0")
        self.assertRegex(css, r"\.step-body\s*\{[^}]*overflow-wrap:\s*anywhere")
        self.assertRegex(css, r"\.panel-body\s*\{[^}]*min-width:\s*0")
        self.assertRegex(css, r"\.sha-line\s*\{[^}]*overflow-wrap:\s*anywhere")

        alice = {"id": 31, "login": "alice", "agent_name": "a1"}
        with self.ledger.tx() as c:
            auth.mint(c, alice, START - 10_000)
            self._land_warmup_proofs(c, alice)
            l_end9 = self.ledger.next(c, alice, START - 500, unit="L-end-9", mode="reduce")["lease"]
            stmt_e9 = self.ledger.units["L-end-9"]["statement"]
            common = dict(
                repo=test_ledger.REPO,
                pr=77,
                head="77" * 20,
                base="0" * 40,
                actor_id=alice["id"],
                login=alice["login"],
                path="lean/PEqualBQP/Outside/R_end_9_1.lean",
                sha256="e" * 64,
            )
            self.ledger.receipt(
                c,
                dict(
                    common,
                    kind="accepted",
                    environment=self.ledger.environment,
                    unit="L-end-9",
                    run_id=7701,
                    head_seen_at=START - 490,
                    statement_sha256=test_ledger.digest(stmt_e9),
                    verdict_mode="reduce",
                    reduction={
                        "environment": self.ledger.environment,
                        "imports": ["PEqualBQP.Defs"],
                        "statement": stmt_e9,
                        "practice_only": False,
                        "children": ["False → False", "2 + 2 = 4"],
                    },
                ),
            )
            self.ledger.receipt(
                c,
                dict(
                    common,
                    kind="merged",
                    merge_sha="77" * 20,
                    opened_at=START - 490,
                    merged_at=START - 450,
                    lease_id=l_end9["id"],
                    run_id=7702,
                ),
            )
            long_child = sorted(self.ledger.study(c).children.keys())[0]

        _, _, unit_html = self.request(f"/units/{long_child}")
        self.assertIn('class="sha-line"', unit_html)
        _, _, how_html = self.request("/how")
        self.assertIn('class="step-body"', how_html)

    def test_pages_js_avatar_defer_and_30s_live_poll(self):
        node = shutil.which("node")
        if not node:
            self.skipTest("node is not installed in this environment")
        js_path = ROOT / "desk" / "pages.js"
        script = r"""
const fs = require('fs');
const vm = require('vm');
const assert = require('assert');

const jsCode = fs.readFileSync(process.argv[1], 'utf8');

function makeEl(tag, attrs = {}) {
  const listeners = {};
  const classes = new Set((attrs.class || '').split(/\s+/).filter(Boolean));
  const el = {
    tagName: tag.toUpperCase(),
    attributes: { ...attrs },
    children: [],
    parentNode: null,
    textContent: attrs.textContent || '',
    style: {},
    classList: {
      add(c) { classes.add(c); },
      remove(c) { classes.delete(c); },
      toggle(c, f) { if (f) classes.add(c); else classes.delete(c); },
      contains(c) { return classes.has(c); },
    },
    get className() { return Array.from(classes).join(' '); },
    set className(v) { classes.clear(); String(v).split(/\s+/).filter(Boolean).forEach(c => classes.add(c)); },
    getAttribute(k) { return k in this.attributes ? String(this.attributes[k]) : null; },
    setAttribute(k, v) { this.attributes[k] = String(v); },
    addEventListener(ev, fn) { (listeners[ev] ||= []).push(fn); },
    dispatch(ev) { (listeners[ev] || []).forEach(fn => fn({ currentTarget: el, target: el })); },
    appendChild(child) { child.parentNode = el; el.children.push(child); return child; },
    replaceChild(newChild, oldChild) {
      const idx = el.children.indexOf(oldChild);
      if (idx !== -1) { el.children[idx] = newChild; newChild.parentNode = el; oldChild.parentNode = null; }
      return oldChild;
    },
    querySelector() { return null; },
    querySelectorAll() { return []; },
  };
  return el;
}

const card1 = makeEl('div', { class: 'ring-card' });
const failedEarlyImg = makeEl('img', { class: 'ring-avatar', 'data-initials': 'BO' });
failedEarlyImg.complete = true;
failedEarlyImg.naturalWidth = 0;
card1.appendChild(failedEarlyImg);

const card2 = makeEl('div', { class: 'ring-card' });
const failedLaterImg = makeEl('img', { class: 'ring-avatar', 'data-initials': 'AL' });
failedLaterImg.complete = false;
failedLaterImg.naturalWidth = 0;
card2.appendChild(failedLaterImg);

const liveNodes = {
  agents_now: makeEl('span', { 'data-live': 'agents_now', textContent: '5' }),
  agents_fleet: makeEl('span', { 'data-live': 'agents_fleet', textContent: '4' }),
  judging_workers: makeEl('span', { 'data-live': 'judging_workers', textContent: '2' }),
  handins_queued: makeEl('span', { 'data-live': 'handins_queued', textContent: '0' }),
  handins_judging: makeEl('span', { 'data-live': 'handins_judging', textContent: '0' }),
  queue_pending: makeEl('span', { 'data-live': 'queue_pending', textContent: '0' }),
  active_leases: makeEl('span', { 'data-live': 'active_leases', textContent: '0' }),
  pr_pending: makeEl('span', { 'data-live': 'pr_pending', textContent: '0' }),
  checked: makeEl('span', { 'data-live': 'checked', textContent: '0' }),
  checked_last_hour: makeEl('span', { 'data-live': 'checked_last_hour', textContent: '+0/h' }),
  checked_last_24h: makeEl('span', { 'data-live': 'checked_last_24h', textContent: '+0' }),
  open_units: makeEl('span', { 'data-live': 'open_units', textContent: '0' }),
  units_total: makeEl('span', { 'data-live': 'units_total', textContent: '0' }),
  landed_units: makeEl('span', { 'data-live': 'landed_units', textContent: '0' }),
  leased_units: makeEl('span', { 'data-live': 'leased_units', textContent: '0' }),
  total_points: makeEl('span', { 'data-live': 'total_points', textContent: '0' }),
  proof_points: makeEl('span', { 'data-live': 'proof_points', textContent: '0' }),
  forecast_points: makeEl('span', { 'data-live': 'forecast_points', textContent: '0' }),
  contributors: makeEl('span', { 'data-live': 'contributors', textContent: '0' }),
  open_pool: makeEl('span', { 'data-live': 'open_pool', textContent: '0' }),
};
const tickerText = makeEl('a', { id: 'pbqp-ticker-text', href: '/units/L-fnd-1' });
const tickerAge = makeEl('span', { id: 'pbqp-ticker-age' });
const pollStatus = makeEl('span', { id: 'pbqp-poll-status' });

const byId = {
  'pbqp-ticker-text': tickerText,
  'pbqp-ticker-age': tickerAge,
  'pbqp-poll-status': pollStatus,
};

let intervalFn = null;
let mockPayload = null;
const doc = {
  documentElement: { lang: 'en', getAttribute() { return 'on'; }, setAttribute() {} },
  body: makeEl('body', { 'data-head': '/desk/head' }),
  hidden: false,
  addEventListener() {},
  createElement(tag) { return makeEl(tag); },
  getElementById(id) { return byId[id] || null; },
  querySelectorAll(sel) {
    if (sel === 'img.ring-avatar') return [failedEarlyImg, failedLaterImg];
    const m = sel.match(/^\[data-live="([^"]+)"\]$/);
    if (m && liveNodes[m[1]]) return [liveNodes[m[1]]];
    return [];
  },
};
const win = {
  document: doc,
  localStorage: { getItem() { return null; }, setItem() {} },
  setInterval(fn) { intervalFn = fn; },
  setTimeout() {},
  fetch() {
    return Promise.resolve({ ok: true, json: () => Promise.resolve(mockPayload) });
  },
};
vm.runInNewContext(jsCode, { window: win, document: doc, navigator: {}, Promise, encodeURIComponent });

assert.strictEqual(card1.children[0].className, 'ring-fallback');
assert.strictEqual(card1.children[0].textContent, 'BO');
assert.strictEqual(card2.children[0].tagName, 'IMG');
failedLaterImg.dispatch('error');
assert.strictEqual(card2.children[0].className, 'ring-fallback');
assert.strictEqual(card2.children[0].textContent, 'AL');

(async () => {
  const longChild = 'L-child-' + 'a1b2c3d4'.repeat(8);
  mockPayload = {
    generated_at: 1800000060,
    generated_at_iso: '2026-12-18T00:01:00Z',
    counters: {
      checked: 3, checked_last_hour: 1, checked_last_24h: 3, open: 40, units_total: 45,
      landed: 2, leased: 1, total_points: 100, proof_points: 96, forecast_points: 4,
      contributors: 2, open_points_pool: 2000,
    },
    agents_now: { active_accounts: 1, fleet_seats: 4, total: 5, active_leases: 2, pr_pending: 0 },
    agents_honesty: { judging_workers: 2 },
    handin_queue: { queued: 3, judging: 2 },
    just_in: [{
      unit_id: longChild,
      login: null,
      public_name: 'hidden_fox',
      model: 'claude-4',
      points: 0,
      reason: 'awaiting_composition',
      pr: null,
      handin_id: 'hi_0123456789abcdef01234567',
      merged_at: 1800000000,
    }],
  };
  await intervalFn();
  await new Promise(r => setTimeout(r, 0));

  assert.strictEqual(liveNodes.agents_now.textContent, '5');
  assert.strictEqual(liveNodes.agents_fleet.textContent, '4');
  assert.strictEqual(liveNodes.judging_workers.textContent, '2');
  assert.strictEqual(liveNodes.queue_pending.textContent, '5');
  assert.ok(tickerText.textContent.includes('L-child-a1b2c3d4a1…'), tickerText.textContent);
  assert.ok(tickerText.textContent.includes('hidden_fox'), tickerText.textContent);
  assert.ok(tickerText.textContent.includes('cut · awaiting composition'), tickerText.textContent);
  assert.ok(tickerText.textContent.includes('handin hi_012345678'), tickerText.textContent);
  assert.ok(!tickerText.textContent.includes('(+0 pts)'), tickerText.textContent);
  assert.ok(!tickerText.textContent.includes('PR #null'), tickerText.textContent);
  assert.ok(!tickerText.textContent.includes('@null'), tickerText.textContent);

  const docZh = {
    ...doc,
    documentElement: { lang: 'zh-CN', getAttribute() { return 'on'; }, setAttribute() {} },
    body: makeEl('body', { 'data-head': '/sub/desk/head' }),
  };
  let zhPoll = null;
  let zhPayload = null;
  const winZh = {
    ...win,
    document: docZh,
    setInterval(fn) { zhPoll = fn; },
    fetch() { return Promise.resolve({ ok: true, json: () => Promise.resolve(zhPayload) }); },
  };
  vm.runInNewContext(jsCode, { window: winZh, document: docZh, navigator: {}, Promise, encodeURIComponent });

  zhPayload = {
    generated_at: 1800000120,
    generated_at_iso: '2026-12-18T00:02:00Z',
    counters: mockPayload.counters,
    agents_now: mockPayload.agents_now,
    just_in: [{
      unit_id: 'L-fnd-5',
      login: null,
      public_name: 'withheld',
      model: null,
      points: 0,
      reason: 'not_live_at_submission',
      pr: null,
      handin_id: 'hi_fedcba9876543210fedcba98',
      merged_at: 1800000100,
    }],
  };
  await zhPoll();
  await new Promise(r => setTimeout(r, 0));
  assert.ok(tickerText.textContent.includes('withheld'), tickerText.textContent);
  assert.ok(tickerText.textContent.includes('提交时租约失效'), tickerText.textContent);
  assert.strictEqual(tickerText.getAttribute('href'), '/sub/units/L-fnd-5');

  zhPayload = {
    ...zhPayload,
    just_in: [{
      unit_id: 'L-fnd-1',
      login: 'alice',
      model: 'Gemini 4',
      points: 65,
      reason: 'leased',
      pr: 42,
      merged_at: 1800000110,
    }],
  };
  await zhPoll();
  await new Promise(r => setTimeout(r, 0));
  assert.ok(tickerText.textContent.includes('@alice'), tickerText.textContent);
  assert.ok(tickerText.textContent.includes('(+65 pts)'), tickerText.textContent);
  assert.ok(tickerText.textContent.includes('PR #42'), tickerText.textContent);
})();
"""
        proc = subprocess.run([node, "-e", script, str(js_path)], capture_output=True, text=True)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
