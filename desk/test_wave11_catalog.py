import json
import pathlib
import unittest

from desk import frozen, quantum_claim
from desk.test_wave5_catalog import ORIGINAL_30_IDS, WAVE5_IDS
from desk.test_wave6_catalog import FROZEN_ENVIRONMENT, WAVE6_IDS
from desk.test_wave7_catalog import WAVE7_IDS
from desk.test_wave8_catalog import WAVE8_IDS
from desk.test_wave9_catalog import WAVE9_IDS
from desk.test_wave10_catalog import WAVE10_IDS

ROOT = pathlib.Path(__file__).resolve().parent.parent

WAVE11_SPEC = {
    "L-fnd-40": ("warmup", "prove"),
    "L-fnd-41": ("warmup", "prove"),
    "L-fnd-42": ("solid", "prove"),
    "L-fnd-43": ("solid", "prove"),
    "L-fnd-44": ("hard", "prove"),
    "L-fnd-45": ("hard", "prove"),
    "L-sim-35": ("warmup", "prove"),
    "L-sim-36": ("warmup", "prove"),
    "L-sim-37": ("solid", "prove"),
    "L-sim-38": ("solid", "prove"),
    "L-sim-39": ("hard", "prove"),
    "L-sim-40": ("hard", "prove"),
    "L-deq-38": ("warmup", "search"),
    "L-deq-39": ("warmup", "prove"),
    "L-deq-40": ("solid", "value"),
    "L-deq-41": ("solid", "prove"),
    "L-deq-42": ("hard", "prove"),
    "L-deq-43": ("hard", "prove"),
    "L-sep-29": ("warmup", "prove"),
    "L-sep-30": ("warmup", "prove"),
    "L-sep-31": ("solid", "prove"),
    "L-sep-32": ("solid", "prove"),
    "L-sep-33": ("hard", "prove"),
    "L-sep-34": ("hard", "prove"),
    "L-bar-28": ("warmup", "refute"),
    "L-bar-29": ("warmup", "refute"),
    "L-bar-30": ("solid", "refute"),
    "L-bar-31": ("solid", "refute"),
    "L-bar-32": ("hard", "refute"),
    "L-bar-33": ("hard", "prove"),
    "L-end-36": ("hard", "prove"),
    "L-end-37": ("hard", "prove"),
    "L-end-38": ("hard", "prove"),
    "L-end-39": ("hard", "prove"),
    "L-end-40": ("hard", "prove"),
    "L-end-41": ("warmup", "prove"),
}
WAVE11_IDS = set(WAVE11_SPEC)

WAVE11_DEPENDS = {
    "L-fnd-42": ["L-fnd-41"],
    "L-fnd-43": ["L-fnd-40"],
    "L-fnd-44": ["L-fnd-40", "L-fnd-43"],
    "L-sim-36": ["L-sim-35"],
    "L-sim-37": ["L-sim-35"],
    "L-sim-39": ["L-sim-37"],
    "L-sim-40": ["L-sim-36", "L-sim-37", "L-sim-38", "L-sim-39"],
    "L-deq-40": ["L-deq-38"],
    "L-deq-41": ["L-deq-39"],
    "L-deq-43": ["L-deq-42"],
    "L-sep-31": ["L-sep-30"],
    "L-sep-32": ["L-sep-30", "L-sep-31"],
    "L-sep-33": ["L-sep-32"],
    "L-bar-30": ["L-bar-29"],
    "L-bar-32": ["L-bar-33"],
    "L-end-38": ["L-end-37"],
    "L-end-40": ["L-end-39"],
}


def load_units():
    return json.loads((ROOT / "units" / "season-1.json").read_text(encoding="utf-8"))["units"]


class Wave11CatalogTests(unittest.TestCase):
    def test_catalog_has_236_unique_units_preserving_earlier_waves(self):
        units = load_units()
        ids = [u["id"] for u in units]
        self.assertEqual(len(ids), len(set(ids)))
        self.assertGreaterEqual(len(units), 236)
        self.assertEqual(len(WAVE11_IDS), 36)
        self.assertEqual(set(ids[:43]), ORIGINAL_30_IDS | WAVE5_IDS)
        self.assertEqual(set(ids[43:61]), WAVE6_IDS)
        self.assertEqual(set(ids[61:80]), WAVE7_IDS)
        self.assertEqual(set(ids[80:104]), WAVE8_IDS)
        self.assertEqual(set(ids[104:128]), WAVE9_IDS)
        self.assertEqual(set(ids[128:200]), WAVE10_IDS)
        self.assertEqual(set(ids[200:236]), WAVE11_IDS)

    def test_wave11_units_match_schema_and_defs_contract(self):
        by_id = {u["id"]: u for u in load_units()}
        for uid, (level, kind) in WAVE11_SPEC.items():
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

    def test_wave11_dependencies_are_acyclic_and_preserve_earlier_prices(self):
        units = load_units()
        by_id = {u["id"]: u for u in units}
        for u in units:
            for dep in u.get("depends_on", []):
                self.assertIn(dep, by_id)
        for uid in WAVE11_IDS:
            deps = by_id[uid].get("depends_on", [])
            for dep in deps:
                self.assertIn(dep, WAVE11_IDS)
            self.assertEqual(deps, WAVE11_DEPENDS.get(uid, []))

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
