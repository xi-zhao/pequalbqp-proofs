import json
import pathlib
import unittest

from desk import frozen
from desk.test_wave5_catalog import ORIGINAL_30_IDS, WAVE5_IDS

ROOT = pathlib.Path(__file__).resolve().parent.parent

WAVE6_LEVELS = {
    "L-fnd-12": "solid", "L-fnd-13": "solid", "L-fnd-14": "hard", "L-fnd-15": "hard",
    "L-sim-7": "solid", "L-sim-8": "hard", "L-sim-9": "hard", "L-sim-10": "hard",
    "L-deq-11": "solid", "L-deq-12": "solid", "L-deq-13": "hard", "L-deq-14": "hard",
    "L-sep-3": "hard", "L-sep-4": "solid", "L-sep-5": "hard",
    "L-bar-4": "hard", "L-bar-5": "hard", "L-end-12": "hard",
}
WAVE6_IDS = set(WAVE6_LEVELS)

# Environment digest of lean/PEqualBQP/Defs at the time Wave 6 was posted: adding units must never
# touch the frozen definitions every statement is read against.
FROZEN_ENVIRONMENT = "1bc7bc9c8a22c2a568c32f1f741dced0882063f6bd6c8553dce4400973e4dcfd"


def load_units():
    return json.loads((ROOT / "units" / "season-1.json").read_text(encoding="utf-8"))["units"]


class Wave6CatalogTests(unittest.TestCase):
    def test_catalog_has_61_unique_units_preserving_earlier_waves(self):
        units = load_units()
        ids = [u["id"] for u in units]
        self.assertEqual(len(ids), len(set(ids)))
        self.assertGreaterEqual(len(units), 61)
        self.assertEqual(len(WAVE6_IDS), 18)
        self.assertTrue(ORIGINAL_30_IDS.issubset(ids))
        self.assertTrue(WAVE5_IDS.issubset(ids))
        self.assertTrue(WAVE6_IDS.issubset(ids))
        self.assertTrue((ORIGINAL_30_IDS | WAVE5_IDS | WAVE6_IDS).issubset(ids))
        # Earlier waves stay first and in order; Wave 6 is a pure append.
        self.assertEqual(set(ids[:43]), ORIGINAL_30_IDS | WAVE5_IDS)
        self.assertEqual(set(ids[43:61]), WAVE6_IDS)

    def test_wave6_units_are_reducible_prove_units_against_defs(self):
        by_id = {u["id"]: u for u in load_units()}
        for uid, level in WAVE6_LEVELS.items():
            with self.subTest(uid=uid):
                u = by_id[uid]
                self.assertEqual(u["program"], uid.split("-")[1])
                self.assertEqual(u["level"], level)
                self.assertEqual(u["kind"], "prove")
                self.assertIs(u["reductions"], True)
                self.assertEqual(u["imports"], ["PEqualBQP.Defs"])
                self.assertFalse(u.get("practice_only", False))
                self.assertTrue(frozen.valid_text(u["statement"]))
                self.assertNotIn("sorry", u["statement"])
                self.assertTrue(u["context"].strip())
                self.assertTrue(u["sketch"].strip())
                self.assertEqual(u["dead"], [])

    def test_dependencies_form_a_dag_and_wave6_leaves_old_prices_alone(self):
        units = load_units()
        by_id = {u["id"]: u for u in units}
        for u in units:
            for dep in u.get("depends_on", []):
                self.assertIn(dep, by_id)
        for uid in WAVE6_IDS:
            for dep in by_id[uid].get("depends_on", []):
                self.assertIn(dep, WAVE6_IDS)
        self.assertEqual(by_id["L-sim-10"]["depends_on"], ["L-sim-9"])
        self.assertEqual(by_id["L-deq-14"]["depends_on"], ["L-deq-13"])
        state = {}

        def visit(uid):
            self.assertNotEqual(state.get(uid), "open", f"dependency cycle through {uid}")
            if state.get(uid) == "done":
                return
            state[uid] = "open"
            for dep in by_id[uid].get("depends_on", []):
                visit(dep)
            state[uid] = "done"

        for uid in by_id:
            visit(uid)

    def test_frozen_environment_digest_unchanged(self):
        self.assertEqual(frozen.environment(ROOT), FROZEN_ENVIRONMENT)


if __name__ == "__main__":
    unittest.main()
