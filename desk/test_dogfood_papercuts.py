"""Regression tests for live dogfooding papercuts: stranded accepted recovery, startup opened_at, and JS cache busting."""

import hashlib
import json
from pathlib import Path
import tempfile
import time
import unittest

from desk import fairness, handins, ledger, pages

ROOT = Path(__file__).resolve().parents[1]
CATALOG = json.loads((ROOT / "units" / "season-1.json").read_text(encoding="utf-8"))["units"]


class DogfoodPapercutTests(unittest.TestCase):
    def test_pages_js_tag_includes_content_hash_cache_buster(self):
        expected = hashlib.sha256(pages.JS_ASSET.encode("utf-8")).hexdigest()[:8]
        self.assertEqual(pages.JS_VERSION, expected)
        html = pages.page("Test", "home", "", "<p>ok</p>", lang="en")
        self.assertIn(f'<script src="{pages.JS_PATH}?v={expected}" defer></script>', html)

    def test_ledger_init_syncs_new_catalog_units_into_unit_opened_at(self):
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "season.sqlite"
            # Boot with first 20 units (simulating pre-Wave-6 deployment)
            subset = CATALOG[:20]
            l1 = ledger.Ledger(str(db), subset, "xi-zhao/pequalbqp-proofs", clock=lambda: 1700000000)
            with l1.connect() as c:
                before = {r[0] for r in c.execute("SELECT unit_id FROM unit_opened_at").fetchall()}
            self.assertEqual(len(before), 20)
            # Reopen with full catalog (simulating Wave 6 deploy): new units must get opened_at immediately on boot
            l2 = ledger.Ledger(str(db), CATALOG, "xi-zhao/pequalbqp-proofs", clock=lambda: 1700005000)
            with l2.connect() as c:
                after = {r[0]: int(r[1]) for r in c.execute("SELECT unit_id, opened_at FROM unit_opened_at").fetchall()}
            self.assertEqual(len(after), len(CATALOG))
            # Original 20 preserve starts_at; newly added Wave 6 units receive boot timestamp
            self.assertEqual(after[subset[0]["id"]], 1700000000)
            self.assertEqual(after[CATALOG[-1]["id"]], 1700005000)

    def test_claim_recovers_stranded_accepted_handin_after_timeout(self):
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "season.sqlite"
            lg = ledger.Ledger(str(db), CATALOG, "xi-zhao/pequalbqp-proofs", clock=lambda: 1700000000)
            now = 1700010000
            timeout_s = handins.ACCEPTED_LAND_TIMEOUT_S
            with lg.tx() as c:
                c.execute(
                    """INSERT INTO handins(
                        id, unit_id, actor_id, login, agent_name, model, lease_id, kind, path,
                        content_blob, proof_sha256, statement_sha256, status, retry_count,
                        created_at, judged_at, landed_commit_sha
                    ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)""",
                    (
                        "hi_stranded00000001", "L-fnd-8", 1, "alice", "a1", "m1", "b" * 32,
                        "check", "lean/PEqualBQP/Outside/L_fnd_8.lean",
                        "import PEqualBQP.Defs\n", "c" * 64, "d" * 64,
                        "accepted", 0, now - timeout_s, now - (timeout_s - 60), None,
                    ),
                )
                # Not stale yet (timeout_s - 60 < timeout_s): must NOT reclaim yet
                r_early = handins.claim(c, lg, {"worker_id": "w1"}, now)
                self.assertEqual(r_early, {"claimed": False})

                # Past ACCEPTED_LAND_TIMEOUT_S: recovers & claims!
                r_rec = handins.claim(c, lg, {"worker_id": "w1"}, now + 61)
                self.assertTrue(r_rec["claimed"])
                self.assertEqual(r_rec["handin"]["id"], "hi_stranded00000001")
                row = c.execute("SELECT status, retry_count, reason_code FROM handins WHERE id='hi_stranded00000001'").fetchone()
                self.assertEqual(row["status"], "judging")
                self.assertEqual(row["retry_count"], 1)
                self.assertEqual(row["reason_code"], "land_retry")


if __name__ == "__main__":
    unittest.main()
