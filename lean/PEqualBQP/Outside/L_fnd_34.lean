import Mathlib.Tactic.FinCases
import PEqualBQP.Defs

open PEqualBQP PEqualBQP.UniformLanguages

namespace PEqualBQP.Outside.L_fnd_34

-- Read the column indexed by x. The control is unchanged, so the only
-- possible output has target bit x t + x c in Fin 2.
private lemma cnot_ket {w : ℕ} {c t : Fin w} (hc : c ≠ t) (x : Bits w) :
    (QGate.CNOT c t).mat.mulVec (ket x) = ket (Function.update x t (x t + x c)) := by
  funext y
  have col (U : Op w) : U.mulVec (ket x) y = U y x := by
    simp [Matrix.mulVec, dotProduct, ket, mul_ite]
  rw [col]
  have eq_input : y = x ↔ (∀ j, j ≠ t → y j = x j) ∧ y t = x t := by
    constructor
    · rintro rfl
      exact ⟨fun _ _ => rfl, rfl⟩
    · rintro ⟨away, bit⟩
      funext j
      by_cases h : j = t <;> simp [h, bit, away]
  have eq_output (d : Fin 2) :
      y = Function.update x t d ↔ (∀ j, j ≠ t → y j = x j) ∧ y t = d := by
    constructor
    · rintro rfl
      exact ⟨fun _ h => Function.update_of_ne h .., by simp⟩
    · rintro ⟨away, bit⟩
      funext j
      by_cases h : j = t <;> simp [h, bit, away]
  simp only [QGate.mat, Gate.mat, controlled, Matrix.of_apply, ite_eq_right hc,
    ket, eq_input, eq_output]
  by_cases away : ∀ j, j ≠ t → y j = x j
  · simp only [and_iff_right away, ite_eq_left away, away c hc]
    generalize x c = a
    generalize x t = b
    generalize y t = d
    fin_cases a <;> fin_cases b <;> fin_cases d <;> rfl
  · simp [away]

end PEqualBQP.Outside.L_fnd_34

open PEqualBQP.Outside.L_fnd_34

theorem PEqualBQP.Outside.L_fnd_34 :
    (∀ (w : ℕ) (u dst : Fin w) (hu : u ≠ dst) (x : Bits w),
      runQ [QGate.rnand ⟨u, u, dst, hu, hu⟩, QGate.CNOT u dst] (ket x) =
        ket (Function.update x dst (1 - x dst))) ∧
    (∀ (w : ℕ) (a b dst : Fin w) (ha : a ≠ dst) (hb : b ≠ dst) (x : Bits w),
      runQ [QGate.rnand ⟨a, b, dst, ha, hb⟩, QGate.rnand ⟨a, a, dst, ha, ha⟩,
        QGate.CNOT a dst] (ket x) = ket (Function.update x dst (x dst + x a * x b))) := by
  constructor
  · intro w u dst hu x
    have flip : ∀ d p : Fin 2, d + (1 - p * p) + p = 1 - d := by decide
    simp only [runQ, List.foldl_cons, List.foldl_nil, QGate.rnand_ket, cnot_ket hu]
    simp [Nand.toggle, Nand.value, hu, flip]
  · intro w a b dst ha hb x
    have ccx : ∀ d p q : Fin 2, d + (1 - p * q) + (1 - p * p) + p = d + p * q := by
      decide
    simp only [runQ, List.foldl_cons, List.foldl_nil, QGate.rnand_ket, cnot_ket ha]
    simp [Nand.toggle, Nand.value, ha, ccx]
