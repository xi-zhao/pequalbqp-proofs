import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_28

variable {n : ℕ} (q : Fin n)

-- In a fixed row only the intermediate bit at q can vary.
theorem lift_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit q A * onQubit q B = onQubit q (A * B) := by
  ext x y
  let put : Fin 2 → Bits n := fun b => Function.update x q b
  have at_q (b) : put b q = b := Function.update_self q b x
  have away (b) (j) (hj : j ≠ q) : put b j = x j :=
    Function.update_of_ne hj b x
  have inj : Function.Injective put := by
    intro a b h
    simpa only [at_q] using congrFun h q
  let term := fun z => onQubit q A x z * onQubit q B z y
  have vanishes (z : Bits n) (hz : z ∉ Set.range put) : term z = 0 := by
    have mismatch : ¬ (∀ j, j ≠ q → x j = z j) := by
      intro h
      apply hz
      refine ⟨z q, ?_⟩
      funext j
      by_cases hj : j = q
      · subst j
        exact at_q _
      · exact (away _ j hj).trans (h j hj)
    simp [term, onQubit, mismatch]
  have row (b) : ∀ j, j ≠ q → x j = put b j := fun j hj => (away b j hj).symm
  have col (b) : (∀ j, j ≠ q → put b j = y j) ↔ (∀ j, j ≠ q → x j = y j) :=
    ⟨fun h j hj => (row b j hj).trans (h j hj),
     fun h j hj => (away b j hj).trans (h j hj)⟩
  rw [Matrix.mul_apply]
  change (∑ z, term z) = _
  rw [← Fintype.sum_of_injective put inj (fun b => term (put b)) term vanishes (fun _ => rfl)]
  simp only [term, onQubit, Matrix.of_apply, ite_eq_left (row _), col, at_q]
  by_cases agree : ∀ j, j ≠ q → x j = y j
  · simp only [ite_eq_left agree, Matrix.mul_apply]
  · simp only [ite_eq_right agree, mul_zero, Finset.sum_const_zero]

theorem lift_neg (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit q (-A) = -onQubit q A := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.neg_apply]
  split <;> simp

theorem lift_one : onQubit q 1 = (1 : Op n) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [onQubit]
  · simp only [onQubit, Matrix.of_apply, Matrix.one_apply, ite_eq_right h]
    split
    · rename_i away
      exact ite_eq_right (fun hq => h (funext fun j => by
        by_cases hj : j = q
        · subst j
          exact hq
        · exact away j hj))
    · rfl

end PEqualBQP.Outside.L_fnd_28

open PEqualBQP PEqualBQP.Outside.L_fnd_28

theorem PEqualBQP.Outside.L_fnd_28 :
    ∀ (n : ℕ) (q : Fin n),
      (Gate.X q).mat * (Gate.Z q).mat = -((Gate.Z q).mat * (Gate.X q).mat) ∧
      ((Gate.X q).mat * (Gate.Z q).mat) ^ 2 = -(1 : Op n) := by
  have anti : matX * matZ = -(matZ * matX) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [matX, matZ, Matrix.mul_apply, Fin.sum_univ_two]
  have square : (matX * matZ) * (matX * matZ) = -1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [matX, matZ, Matrix.mul_apply, Fin.sum_univ_two]
  intro n q
  simp only [Gate.mat, lift_mul]
  constructor
  · rw [anti, lift_neg]
  · rw [pow_two, lift_mul, square, lift_neg, lift_one]
