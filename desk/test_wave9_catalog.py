import json
import pathlib
import unittest

from desk import frozen
from desk.test_wave5_catalog import ORIGINAL_30_IDS, WAVE5_IDS
from desk.test_wave6_catalog import FROZEN_ENVIRONMENT, WAVE6_IDS
from desk.test_wave7_catalog import WAVE7_IDS
from desk.test_wave8_catalog import WAVE8_IDS

ROOT = pathlib.Path(__file__).resolve().parent.parent

WAVE9_SPEC = {
    "L-fnd-24": ("solid", "prove"),
    "L-fnd-25": ("solid", "prove"),
    "L-fnd-26": ("hard", "prove"),
    "L-fnd-27": ("hard", "prove"),
    "L-sep-13": ("solid", "prove"),
    "L-sep-14": ("hard", "prove"),
    "L-sep-15": ("hard", "prove"),
    "L-sep-16": ("hard", "prove"),
    "L-sim-19": ("solid", "prove"),
    "L-sim-20": ("hard", "prove"),
    "L-sim-21": ("hard", "prove"),
    "L-sim-22": ("hard", "prove"),
    "L-deq-22": ("solid", "prove"),
    "L-deq-23": ("hard", "value"),
    "L-deq-24": ("hard", "prove"),
    "L-deq-25": ("hard", "prove"),
    "L-bar-12": ("solid", "refute"),
    "L-bar-13": ("hard", "refute"),
    "L-bar-14": ("hard", "refute"),
    "L-bar-15": ("hard", "refute"),
    "L-end-20": ("hard", "prove"),
    "L-end-21": ("hard", "prove"),
    "L-end-22": ("hard", "prove"),
    "L-end-23": ("hard", "prove"),
}
WAVE9_IDS = set(WAVE9_SPEC)


def load_units():
    return json.loads((ROOT / "units" / "season-1.json").read_text(encoding="utf-8"))["units"]


class Wave9CatalogTests(unittest.TestCase):
    def test_catalog_has_128_unique_units_preserving_earlier_waves(self):
        units = load_units()
        ids = [u["id"] for u in units]
        self.assertEqual(len(ids), len(set(ids)))
        self.assertGreaterEqual(len(units), 128)
        self.assertEqual(len(WAVE9_IDS), 24)
        self.assertEqual(set(ids[:43]), ORIGINAL_30_IDS | WAVE5_IDS)
        self.assertEqual(set(ids[43:61]), WAVE6_IDS)
        self.assertEqual(set(ids[61:80]), WAVE7_IDS)
        self.assertEqual(set(ids[80:104]), WAVE8_IDS)
        self.assertEqual(set(ids[104:128]), WAVE9_IDS)

    def test_wave9_units_match_schema_and_defs_contract(self):
        by_id = {u["id"]: u for u in load_units()}
        for uid, (level, kind) in WAVE9_SPEC.items():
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

    def test_wave9_dependencies_are_acyclic_and_preserve_earlier_prices(self):
        units = load_units()
        by_id = {u["id"]: u for u in units}
        for uid in WAVE9_IDS:
            for dep in by_id[uid].get("depends_on", []):
                self.assertIn(dep, WAVE9_IDS)
        self.assertEqual(by_id["L-fnd-25"]["depends_on"], ["L-fnd-24"])
        self.assertEqual(by_id["L-sep-14"]["depends_on"], ["L-sep-13"])
        self.assertEqual(by_id["L-sim-20"]["depends_on"], ["L-sim-19"])
        self.assertEqual(by_id["L-sim-21"]["depends_on"], ["L-sim-20"])
        self.assertEqual(by_id["L-sim-22"]["depends_on"], ["L-sim-19"])
        self.assertEqual(by_id["L-deq-24"]["depends_on"], ["L-fnd-26"])
        self.assertEqual(by_id["L-deq-25"]["depends_on"], ["L-deq-24"])
        self.assertEqual(by_id["L-bar-15"]["depends_on"], ["L-bar-14"])
        self.assertEqual(by_id["L-end-20"]["depends_on"], ["L-fnd-25"])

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
