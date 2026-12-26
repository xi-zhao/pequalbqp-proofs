import json
import pathlib
import unittest

from desk import frozen
from desk.test_wave5_catalog import ORIGINAL_30_IDS, WAVE5_IDS
from desk.test_wave6_catalog import FROZEN_ENVIRONMENT, WAVE6_IDS
from desk.test_wave7_catalog import WAVE7_IDS

ROOT = pathlib.Path(__file__).resolve().parent.parent

WAVE8_SPEC = {
    "L-fnd-20": ("solid", "prove"),
    "L-fnd-21": ("solid", "prove"),
    "L-fnd-22": ("solid", "prove"),
    "L-fnd-23": ("hard", "prove"),
    "L-sim-15": ("solid", "prove"),
    "L-sim-16": ("hard", "prove"),
    "L-sim-17": ("hard", "prove"),
    "L-sim-18": ("hard", "prove"),
    "L-deq-18": ("solid", "prove"),
    "L-deq-19": ("solid", "prove"),
    "L-deq-20": ("hard", "prove"),
    "L-deq-21": ("hard", "value"),
    "L-sep-9": ("solid", "prove"),
    "L-sep-10": ("solid", "prove"),
    "L-sep-11": ("hard", "prove"),
    "L-sep-12": ("hard", "prove"),
    "L-bar-8": ("solid", "refute"),
    "L-bar-9": ("hard", "refute"),
    "L-bar-10": ("hard", "refute"),
    "L-bar-11": ("hard", "refute"),
    "L-end-16": ("solid", "prove"),
    "L-end-17": ("hard", "prove"),
    "L-end-18": ("hard", "prove"),
    "L-end-19": ("hard", "prove"),
}
WAVE8_IDS = set(WAVE8_SPEC)


def load_units():
    return json.loads((ROOT / "units" / "season-1.json").read_text(encoding="utf-8"))["units"]


class Wave8CatalogTests(unittest.TestCase):
    def test_catalog_has_104_unique_units_preserving_earlier_waves(self):
        units = load_units()
        ids = [u["id"] for u in units]
        self.assertEqual(len(ids), len(set(ids)))
        self.assertGreaterEqual(len(units), 104)
        self.assertEqual(len(WAVE8_IDS), 24)
        self.assertEqual(set(ids[:43]), ORIGINAL_30_IDS | WAVE5_IDS)
        self.assertEqual(set(ids[43:61]), WAVE6_IDS)
        self.assertEqual(set(ids[61:80]), WAVE7_IDS)
        self.assertEqual(set(ids[80:104]), WAVE8_IDS)

    def test_wave8_units_match_schema_and_defs_contract(self):
        by_id = {u["id"]: u for u in load_units()}
        for uid, (level, kind) in WAVE8_SPEC.items():
            with self.subTest(uid=uid):
                u = by_id[uid]
                self.assertEqual(u["program"], uid.split("-")[1])
                self.assertEqual(u["level"], level)
                self.assertEqual(u["kind"], kind)
                self.assertIs(u["reductions"], kind == "prove")
                self.assertEqual(u["imports"], ["PEqualBQP.Defs"])
                self.assertFalse(u.get("practice_only", False))
                self.assertTrue(frozen.valid_text(u["statement"]))
                self.assertNotIn("sorry", u["statement"])
                self.assertTrue(u["context"].strip())
                self.assertTrue(u["sketch"].strip())
                self.assertEqual(u["dead"], [])

    def test_wave8_dependencies_are_acyclic_and_preserve_earlier_prices(self):
        units = load_units()
        by_id = {u["id"]: u for u in units}
        for uid in WAVE8_IDS:
            for dep in by_id[uid].get("depends_on", []):
                self.assertIn(dep, WAVE8_IDS)
        self.assertEqual(by_id["L-sim-16"]["depends_on"], ["L-fnd-20"])
        self.assertEqual(by_id["L-sim-17"]["depends_on"], ["L-fnd-21"])
        self.assertEqual(by_id["L-deq-21"]["depends_on"], ["L-deq-20"])
        self.assertEqual(by_id["L-sep-11"]["depends_on"], ["L-sep-9"])
        self.assertEqual(by_id["L-sep-12"]["depends_on"], ["L-sep-11"])
        self.assertEqual(by_id["L-bar-9"]["depends_on"], ["L-sep-12"])
        self.assertEqual(by_id["L-bar-11"]["depends_on"], ["L-bar-10"])
        self.assertEqual(by_id["L-end-19"]["depends_on"], ["L-fnd-22"])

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
