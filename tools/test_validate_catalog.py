import json
from pathlib import Path
import shutil
import unittest

from tools import validate_catalog

ROOT = Path(__file__).resolve().parents[1]

INLINE_MATCH_STMT = (
    "∀ (n : ℕ) (C : PEqualBQP.Circuit n), "
    "PEqualBQP.Circuit.mat (C.reverse.map (fun g : PEqualBQP.Gate n => "
    "match g with "
    "| .S q => PEqualBQP.Gate.Sdg q "
    "| .Sdg q => PEqualBQP.Gate.S q "
    "| .T q => PEqualBQP.Gate.Tdg q "
    "| .Tdg q => PEqualBQP.Gate.T q "
    "| g' => g')) = Matrix.conjTranspose (PEqualBQP.Circuit.mat C)"
)

CASES_ON_STMT = (
    "∀ (n : ℕ) (C : PEqualBQP.Circuit n), "
    "PEqualBQP.Circuit.mat (C.reverse.map (fun g : PEqualBQP.Gate n => "
    "PEqualBQP.Gate.casesOn (motive := fun _ => PEqualBQP.Gate n) g "
    "PEqualBQP.Gate.H PEqualBQP.Gate.Sdg PEqualBQP.Gate.S "
    "PEqualBQP.Gate.Tdg PEqualBQP.Gate.T PEqualBQP.Gate.X "
    "PEqualBQP.Gate.Z PEqualBQP.Gate.CNOT PEqualBQP.Gate.CZ)) = "
    "Matrix.conjTranspose (PEqualBQP.Circuit.mat C)"
)


class ValidateCatalogTests(unittest.TestCase):
    def test_check_structure_accepts_season_1_catalog(self):
        catalog = json.loads((ROOT / "units" / "season-1.json").read_text(encoding="utf-8"))
        units = validate_catalog.check_structure(catalog)
        self.assertGreater(len(units), 0)

    @unittest.skipUnless(shutil.which("lake"), "lake not on PATH")
    def test_check_lean_types_rejects_inline_match_and_accepts_cases_on(self):
        with self.assertRaises(RuntimeError) as ctx:
            validate_catalog.check_lean_types(
                [{"id": "L-syn-match", "kind": "prove", "statement": INLINE_MATCH_STMT}]
            )
        self.assertIn("match_1", str(ctx.exception))
        validate_catalog.check_lean_types(
            [{"id": "L-syn-cases", "kind": "prove", "statement": CASES_ON_STMT}]
        )

    @unittest.skipUnless(shutil.which("lake"), "lake not on PATH")
    def test_season_1_catalog_passes_lean_statement_isolation(self):
        catalog = json.loads((ROOT / "units" / "season-1.json").read_text(encoding="utf-8"))
        units = validate_catalog.check_structure(catalog)
        validate_catalog.check_lean_types(units)


if __name__ == "__main__":
    unittest.main()
