import json
import pathlib
import unittest

from desk import frozen, quantum_claim
from desk.test_wave5_catalog import ORIGINAL_30_IDS, WAVE5_IDS
from desk.test_wave6_catalog import FROZEN_ENVIRONMENT, WAVE6_IDS
from desk.test_wave7_catalog import WAVE7_IDS
from desk.test_wave8_catalog import WAVE8_IDS
from desk.test_wave9_catalog import WAVE9_IDS

ROOT = pathlib.Path(__file__).resolve().parent.parent

WAVE10_SPEC = {
    "L-fnd-28": ("warmup", "prove"),
    "L-fnd-29": ("warmup", "prove"),
    "L-fnd-30": ("warmup", "prove"),
    "L-fnd-31": ("solid", "prove"),
    "L-fnd-32": ("solid", "prove"),
    "L-fnd-33": ("solid", "prove"),
    "L-fnd-34": ("solid", "prove"),
    "L-fnd-35": ("solid", "prove"),
    "L-fnd-36": ("hard", "prove"),
    "L-fnd-37": ("hard", "prove"),
    "L-fnd-38": ("hard", "prove"),
    "L-fnd-39": ("hard", "prove"),
    "L-sim-23": ("warmup", "prove"),
    "L-sim-24": ("warmup", "prove"),
    "L-sim-25": ("solid", "prove"),
    "L-sim-26": ("solid", "prove"),
    "L-sim-27": ("solid", "prove"),
    "L-sim-28": ("solid", "prove"),
    "L-sim-29": ("solid", "prove"),
    "L-sim-30": ("hard", "prove"),
    "L-sim-31": ("hard", "prove"),
    "L-sim-32": ("hard", "prove"),
    "L-sim-33": ("hard", "prove"),
    "L-sim-34": ("hard", "prove"),
    "L-deq-26": ("warmup", "search"),
    "L-deq-27": ("warmup", "prove"),
    "L-deq-28": ("warmup", "prove"),
    "L-deq-29": ("solid", "value"),
    "L-deq-30": ("solid", "search"),
    "L-deq-31": ("solid", "prove"),
    "L-deq-32": ("solid", "prove"),
    "L-deq-33": ("solid", "prove"),
    "L-deq-34": ("hard", "value"),
    "L-deq-35": ("hard", "prove"),
    "L-deq-36": ("hard", "prove"),
    "L-deq-37": ("hard", "prove"),
    "L-sep-17": ("warmup", "prove"),
    "L-sep-18": ("warmup", "prove"),
    "L-sep-19": ("solid", "prove"),
    "L-sep-20": ("solid", "prove"),
    "L-sep-21": ("solid", "prove"),
    "L-sep-22": ("solid", "prove"),
    "L-sep-23": ("hard", "prove"),
    "L-sep-24": ("hard", "prove"),
    "L-sep-25": ("hard", "prove"),
    "L-sep-26": ("hard", "prove"),
    "L-sep-27": ("hard", "prove"),
    "L-sep-28": ("hard", "prove"),
    "L-bar-16": ("warmup", "refute"),
    "L-bar-17": ("warmup", "refute"),
    "L-bar-18": ("solid", "refute"),
    "L-bar-19": ("solid", "refute"),
    "L-bar-20": ("solid", "refute"),
    "L-bar-21": ("solid", "refute"),
    "L-bar-22": ("solid", "refute"),
    "L-bar-23": ("hard", "refute"),
    "L-bar-24": ("hard", "refute"),
    "L-bar-25": ("hard", "refute"),
    "L-bar-26": ("hard", "refute"),
    "L-bar-27": ("hard", "prove"),
    "L-end-24": ("warmup", "prove"),
    "L-end-25": ("warmup", "prove"),
    "L-end-26": ("solid", "prove"),
    "L-end-27": ("solid", "prove"),
    "L-end-28": ("solid", "prove"),
    "L-end-29": ("solid", "prove"),
    "L-end-30": ("hard", "prove"),
    "L-end-31": ("hard", "prove"),
    "L-end-32": ("hard", "prove"),
    "L-end-33": ("hard", "prove"),
    "L-end-34": ("hard", "prove"),
    "L-end-35": ("hard", "prove"),
}
WAVE10_IDS = set(WAVE10_SPEC)

WAVE10_DEPENDS = {
    "L-fnd-35": ["L-fnd-34"],
    "L-fnd-36": ["L-fnd-35"],
    "L-fnd-37": ["L-fnd-36"],
    "L-fnd-38": ["L-fnd-32"],
    "L-fnd-39": ["L-fnd-28", "L-fnd-29", "L-fnd-30", "L-fnd-31"],
    "L-sim-24": ["L-sim-23"],
    "L-sim-27": ["L-sim-25", "L-sim-26"],
    "L-sim-30": ["L-sim-29"],
    "L-sim-34": ["L-sim-27", "L-sim-31"],
    "L-deq-28": ["L-deq-27"],
    "L-deq-33": ["L-deq-32"],
    "L-deq-34": ["L-deq-31"],
    "L-deq-36": ["L-deq-35"],
    "L-sep-19": ["L-sep-18"],
    "L-sep-20": ["L-sep-19"],
    "L-sep-21": ["L-sep-18"],
    "L-sep-23": ["L-sep-22"],
    "L-sep-24": ["L-sep-22"],
    "L-sep-27": ["L-sep-26"],
    "L-bar-20": ["L-bar-19"],
    "L-bar-22": ["L-bar-21"],
    "L-end-27": ["L-end-26"],
    "L-end-31": ["L-end-29"],
    "L-end-32": ["L-end-30"],
}


def load_units():
    return json.loads((ROOT / "units" / "season-1.json").read_text(encoding="utf-8"))["units"]


class Wave10CatalogTests(unittest.TestCase):
    def test_catalog_has_200_unique_units_preserving_earlier_waves(self):
        units = load_units()
        ids = [u["id"] for u in units]
        self.assertEqual(len(ids), len(set(ids)))
        self.assertGreaterEqual(len(units), 200)
        self.assertEqual(len(WAVE10_IDS), 72)
        self.assertEqual(set(ids[:43]), ORIGINAL_30_IDS | WAVE5_IDS)
        self.assertEqual(set(ids[43:61]), WAVE6_IDS)
        self.assertEqual(set(ids[61:80]), WAVE7_IDS)
        self.assertEqual(set(ids[80:104]), WAVE8_IDS)
        self.assertEqual(set(ids[104:128]), WAVE9_IDS)
        self.assertEqual(set(ids[128:200]), WAVE10_IDS)

    def test_wave10_units_match_schema_and_defs_contract(self):
        by_id = {u["id"]: u for u in load_units()}
        for uid, (level, kind) in WAVE10_SPEC.items():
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
                if kind == "search":
                    self.assertIn("search_range", u)
                    quantum_claim.shard(u)
                else:
                    self.assertNotIn("search_range", u)

    def test_wave10_dependencies_are_acyclic_and_preserve_earlier_prices(self):
        units = load_units()
        by_id = {u["id"]: u for u in units}
        for u in units:
            for dep in u.get("depends_on", []):
                self.assertIn(dep, by_id)
        for uid in WAVE10_IDS:
            deps = by_id[uid].get("depends_on", [])
            for dep in deps:
                self.assertIn(dep, WAVE10_IDS)
            self.assertEqual(deps, WAVE10_DEPENDS.get(uid, []))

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
