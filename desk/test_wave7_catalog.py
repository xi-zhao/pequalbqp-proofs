import json
import pathlib
import unittest

from desk import frozen
from desk.test_wave5_catalog import ORIGINAL_30_IDS, WAVE5_IDS
from desk.test_wave6_catalog import FROZEN_ENVIRONMENT, WAVE6_IDS

ROOT = pathlib.Path(__file__).resolve().parent.parent

WAVE7_SPEC = {
    "L-fnd-16": ("solid", "prove"),
    "L-fnd-17": ("solid", "prove"),
    "L-fnd-18": ("solid", "prove"),
    "L-fnd-19": ("hard", "prove"),
    "L-sim-11": ("solid", "prove"),
    "L-sim-12": ("solid", "prove"),
    "L-sim-13": ("hard", "prove"),
    "L-sim-14": ("hard", "prove"),
    "L-deq-15": ("solid", "prove"),
    "L-deq-16": ("solid", "prove"),
    "L-deq-17": ("hard", "prove"),
    "L-sep-6": ("hard", "prove"),
    "L-sep-7": ("solid", "prove"),
    "L-sep-8": ("hard", "prove"),
    "L-bar-6": ("solid", "refute"),
    "L-bar-7": ("hard", "refute"),
    "L-end-13": ("solid", "prove"),
    "L-end-14": ("hard", "prove"),
    "L-end-15": ("hard", "prove"),
}
WAVE7_IDS = set(WAVE7_SPEC)


def load_units():
    return json.loads((ROOT / "units" / "season-1.json").read_text(encoding="utf-8"))["units"]


class Wave7CatalogTests(unittest.TestCase):
    def test_catalog_has_80_unique_units_preserving_earlier_waves(self):
        units = load_units()
        ids = [u["id"] for u in units]
        self.assertEqual(len(ids), len(set(ids)))
        self.assertGreaterEqual(len(units), 80)
        self.assertEqual(len(WAVE7_IDS), 19)
        self.assertEqual(set(ids[:43]), ORIGINAL_30_IDS | WAVE5_IDS)
        self.assertEqual(set(ids[43:61]), WAVE6_IDS)
        self.assertEqual(set(ids[61:80]), WAVE7_IDS)

    def test_wave7_units_match_schema_and_defs_contract(self):
        by_id = {u["id"]: u for u in load_units()}
        for uid, (level, kind) in WAVE7_SPEC.items():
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

    def test_wave7_dependencies_are_acyclic_and_preserve_earlier_prices(self):
        units = load_units()
        by_id = {u["id"]: u for u in units}
        for uid in WAVE7_IDS:
            for dep in by_id[uid].get("depends_on", []):
                self.assertIn(dep, WAVE7_IDS)
        self.assertEqual(by_id["L-sim-13"]["depends_on"], ["L-sim-11"])
        self.assertEqual(by_id["L-deq-17"]["depends_on"], ["L-deq-16"])
        self.assertEqual(by_id["L-end-15"]["depends_on"], ["L-end-14"])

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
