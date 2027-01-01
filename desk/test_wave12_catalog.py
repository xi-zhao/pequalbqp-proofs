import json
import pathlib
import re
import unittest

from desk import frozen, quantum_claim
from desk.test_wave5_catalog import ORIGINAL_30_IDS, WAVE5_IDS
from desk.test_wave6_catalog import FROZEN_ENVIRONMENT, WAVE6_IDS
from desk.test_wave7_catalog import WAVE7_IDS
from desk.test_wave8_catalog import WAVE8_IDS
from desk.test_wave9_catalog import WAVE9_IDS
from desk.test_wave10_catalog import WAVE10_IDS
from desk.test_wave11_catalog import WAVE11_IDS

ROOT = pathlib.Path(__file__).resolve().parent.parent

WAVE12_SPEC = {
    "L-fnd-46": ("warmup", "prove"),
    "L-fnd-47": ("warmup", "prove"),
    "L-fnd-48": ("warmup", "prove"),
    "L-fnd-49": ("solid", "prove"),
    "L-fnd-50": ("solid", "prove"),
    "L-fnd-51": ("solid", "prove"),
    "L-fnd-52": ("hard", "prove"),
    "L-fnd-53": ("hard", "prove"),
    "L-sim-41": ("warmup", "prove"),
    "L-sim-42": ("warmup", "prove"),
    "L-sim-43": ("warmup", "prove"),
    "L-sim-44": ("solid", "prove"),
    "L-sim-45": ("solid", "prove"),
    "L-sim-46": ("solid", "prove"),
    "L-sim-47": ("hard", "prove"),
    "L-sim-48": ("hard", "prove"),
    "L-deq-44": ("warmup", "prove"),
    "L-deq-45": ("warmup", "prove"),
    "L-deq-46": ("warmup", "prove"),
    "L-deq-47": ("solid", "prove"),
    "L-deq-48": ("solid", "prove"),
    "L-deq-49": ("solid", "prove"),
    "L-deq-50": ("hard", "prove"),
    "L-deq-51": ("hard", "prove"),
    "L-sep-35": ("warmup", "prove"),
    "L-sep-36": ("warmup", "prove"),
    "L-sep-37": ("warmup", "prove"),
    "L-sep-38": ("solid", "prove"),
    "L-sep-39": ("solid", "prove"),
    "L-sep-40": ("solid", "prove"),
    "L-sep-41": ("hard", "prove"),
    "L-sep-42": ("hard", "prove"),
    "L-bar-34": ("warmup", "prove"),
    "L-bar-35": ("warmup", "prove"),
    "L-bar-36": ("warmup", "prove"),
    "L-bar-37": ("solid", "prove"),
    "L-bar-38": ("solid", "prove"),
    "L-bar-39": ("solid", "refute"),
    "L-bar-40": ("hard", "prove"),
    "L-bar-41": ("hard", "refute"),
    "L-end-42": ("warmup", "prove"),
    "L-end-43": ("warmup", "prove"),
    "L-end-44": ("warmup", "prove"),
    "L-end-45": ("solid", "prove"),
    "L-end-46": ("solid", "prove"),
    "L-end-47": ("solid", "prove"),
    "L-end-48": ("hard", "prove"),
    "L-end-49": ("warmup", "prove"),
}
WAVE12_IDS = set(WAVE12_SPEC)

WAVE12_DEPENDS = {
    "L-fnd-50": ["L-fnd-48", "L-fnd-49"],
    "L-fnd-52": ["L-fnd-46"],
    "L-sim-44": ["L-sim-41", "L-sim-42", "L-sim-43"],
    "L-sim-46": ["L-sim-45"],
    "L-sim-47": ["L-sim-44", "L-sim-46"],
    "L-sim-48": ["L-sim-44", "L-sim-47"],
    "L-deq-47": ["L-deq-45"],
    "L-deq-49": ["L-deq-44"],
    "L-deq-50": ["L-deq-46", "L-deq-47", "L-deq-48"],
    "L-deq-51": ["L-deq-48", "L-deq-49"],
    "L-sep-39": ["L-sep-35", "L-sep-38"],
    "L-sep-40": ["L-sep-36", "L-sep-39"],
    "L-sep-41": ["L-sep-35"],
    "L-sep-42": ["L-sep-39"],
    "L-bar-37": ["L-bar-36"],
    "L-bar-38": ["L-bar-34", "L-bar-37"],
    "L-bar-39": ["L-bar-36"],
    "L-bar-40": ["L-bar-35"],
    "L-end-45": ["L-end-44"],
    "L-end-48": ["L-end-46", "L-end-47"],
}

FORBIDDEN_STATEMENT_TOKENS = (
    "sorry",
    "admit",
    "axiom ",
    "native_decide",
    "unsafe ",
    "implemented_by",
    "extern ",
    "set_option",
    "maxHeartbeats",
)

FRONTIER_PILLAR_TAGS = (
    "[Pillar A:",
    "[Pillar B:",
    "[Pillar C:",
    "[Pillar D:",
)

# Dead-end research traps banned as positive targets in Wave 12+ units
ANTI_TRAP_PATTERNS = (
    (
        "explicit-term-printing-P=BQP-trap",
        re.compile(
            r"PolyTransduces.*StabRankLE.*BQP\s*⊆\s*P|explicit.*stabilizer.*print.*implies.*BQP",
            re.I,
        ),
    ),
    (
        "single-output-QNC0-separation-trap",
        re.compile(r"single[- ]output.*QNC0.*NC0|QNC\^?0.*single[- ]bit.*separat", re.I),
    ),
    (
        "outdated-quadratic-stabrank-claim",
        re.compile(r"Omega\(n\^2\)\s+barrier|current\s+best.*n\^2", re.I),
    ),
)


def load_units():
    return json.loads((ROOT / "units" / "season-1.json").read_text(encoding="utf-8"))["units"]


class Wave12CatalogTests(unittest.TestCase):
    def test_catalog_has_284_unique_units_preserving_earlier_waves(self):
        units = load_units()
        ids = [u["id"] for u in units]
        self.assertEqual(len(ids), len(set(ids)))
        self.assertEqual(len(units), 284)
        self.assertEqual(len(WAVE12_IDS), 48)
        self.assertEqual(set(ids[:43]), ORIGINAL_30_IDS | WAVE5_IDS)
        self.assertEqual(set(ids[43:61]), WAVE6_IDS)
        self.assertEqual(set(ids[61:80]), WAVE7_IDS)
        self.assertEqual(set(ids[80:104]), WAVE8_IDS)
        self.assertEqual(set(ids[104:128]), WAVE9_IDS)
        self.assertEqual(set(ids[128:200]), WAVE10_IDS)
        self.assertEqual(set(ids[200:236]), WAVE11_IDS)
        self.assertEqual(set(ids[236:284]), WAVE12_IDS)

    def test_wave12_units_match_schema_and_defs_contract(self):
        by_id = {u["id"]: u for u in load_units()}
        for uid, (level, kind) in WAVE12_SPEC.items():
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
                if kind == "refute":
                    self.assertTrue(
                        u["statement"].startswith("¬"),
                        f"{uid} refute statement must be an explicit negation",
                    )
                if kind == "search":
                    self.assertIn("search_range", u)
                    quantum_claim.shard(u)
                else:
                    self.assertNotIn("search_range", u)

    def test_wave12_dependencies_are_acyclic_and_preserve_earlier_prices(self):
        units = load_units()
        by_id = {u["id"]: u for u in units}
        for u in units:
            for dep in u.get("depends_on", []):
                self.assertIn(dep, by_id)
        for uid in WAVE12_IDS:
            deps = by_id[uid].get("depends_on", [])
            for dep in deps:
                self.assertIn(dep, WAVE12_IDS)
            self.assertEqual(deps, WAVE12_DEPENDS.get(uid, []))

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

    def test_wave12_plus_frontier_quality_and_anti_trap_guardrails(self):
        units = load_units()
        wave12_plus = units[236:]
        self.assertGreaterEqual(len(wave12_plus), 48)

        w12 = units[236:284]
        approachable = sum(1 for u in w12 if u["level"] in ("warmup", "solid"))
        self.assertGreaterEqual(approachable, 32)

        per_track = {}
        for u in w12:
            per_track.setdefault(u["program"], {"warmup": 0, "solid": 0, "hard": 0})[u["level"]] += 1
        for track in ("fnd", "sim", "deq", "sep", "bar", "end"):
            self.assertGreaterEqual(per_track[track]["warmup"], 3, f"{track} warmup ladder too thin")
            self.assertGreaterEqual(per_track[track]["solid"], 3, f"{track} solid ladder too thin")

        for u in wave12_plus:
            uid = u["id"]
            stmt = u["statement"]
            ctx = u["context"]
            sketch = u["sketch"]
            with self.subTest(uid=uid):
                for tok in FORBIDDEN_STATEMENT_TOKENS:
                    self.assertNotIn(tok, stmt, f"{uid} uses forbidden token {tok!r}")
                self.assertIsNone(
                    re.search(r"\bmatch\b", stmt),
                    f"{uid} uses 'match' in statement (triggers step4 auxiliary decls)",
                )
                self.assertTrue(
                    any(tag in ctx for tag in FRONTIER_PILLAR_TAGS),
                    f"{uid} context missing Frontier Pillar tag {FRONTIER_PILLAR_TAGS}",
                )
                combined = f"{stmt}\n{ctx}\n{sketch}"
                for trap_name, pat in ANTI_TRAP_PATTERNS:
                    if pat.search(combined):
                        is_obstruction = (
                            "obstruct" in ctx.lower()
                            or "refut" in ctx.lower()
                            or "¬" in stmt
                        )
                        self.assertTrue(
                            is_obstruction,
                            f"{uid} tripped anti-trap rule {trap_name!r} without obstruction/refutation framing",
                        )

    def test_frozen_environment_digest_unchanged(self):
        self.assertEqual(frozen.environment(ROOT), FROZEN_ENVIRONMENT)


if __name__ == "__main__":
    unittest.main()
