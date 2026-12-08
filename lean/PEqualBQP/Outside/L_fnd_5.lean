import Mathlib.Tactic.FinCases
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_5

open PEqualBQP

private def flipBit {n : ℕ} (q : Fin n) (x : Bits n) : Bits n :=
  Function.update x q (1 - x q)

private lemma flipBit_invol {n : ℕ} (q : Fin n) (x : Bits n) :
    flipBit q (flipBit q x) = x := by
  funext j
  by_cases hj : j = q
  · subst hj
    simp only [flipBit, Function.update_self]
    generalize x j = a
    fin_cases a <;> decide
  · simp [flipBit, Function.update_of_ne hj]

private lemma onQubit_matX_apply {n : ℕ} (q : Fin n) (x y : Bits n) :
    onQubit q matX x y = if y = flipBit q x then 1 else 0 := by
  simp only [onQubit, Matrix.of_apply]
  by_cases hy : y = flipBit q x
  · subst hy
    have hall : ∀ j, j ≠ q → x j = flipBit q x j := fun j hj => by
      simp [flipBit, Function.update_of_ne hj]
    rw [if_pos hall, if_pos rfl]
    simp only [flipBit, Function.update_self]
    generalize x q = a
    fin_cases a <;> simp [matX]
  · rw [if_neg hy]
    split_ifs with hall
    · have hneq : y q ≠ 1 - x q := by
        intro heq
        apply hy
        funext j
        by_cases hj : j = q
        · subst hj; simpa [flipBit] using heq
        · simp [flipBit, Function.update_of_ne hj, (hall j hj).symm]
      generalize x q = a at hneq ⊢
      generalize y q = b at hneq ⊢
      fin_cases a <;> fin_cases b <;> simp_all [matX]
    · rfl

end PEqualBQP.Outside.L_fnd_5

theorem PEqualBQP.Outside.L_fnd_5 :
    ∀ (n : ℕ) (q : Fin n), (PEqualBQP.Gate.X q).mat * (PEqualBQP.Gate.X q).mat = 1 := by
  intro n q
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ z : PEqualBQP.Bits n,
    PEqualBQP.onQubit q PEqualBQP.matX x z * PEqualBQP.onQubit q PEqualBQP.matX z y =
    if x = y then 1 else 0
  rw [Finset.sum_eq_single (PEqualBQP.Outside.L_fnd_5.flipBit q x)]
  · rw [PEqualBQP.Outside.L_fnd_5.onQubit_matX_apply, PEqualBQP.Outside.L_fnd_5.onQubit_matX_apply,
      PEqualBQP.Outside.L_fnd_5.flipBit_invol]
    simp [eq_comm]
  · intro z _ hz
    rw [PEqualBQP.Outside.L_fnd_5.onQubit_matX_apply]
    simp [hz]
  · intro h
    exact absurd (Finset.mem_univ _) h
