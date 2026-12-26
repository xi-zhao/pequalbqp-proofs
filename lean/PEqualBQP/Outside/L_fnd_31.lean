import Mathlib.Tactic.FinCases
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_31

variable {n : ℕ}

private lemma z_diag (q : Fin n) :
    (Gate.Z q).mat = Matrix.diagonal (fun x => if x q = 0 then (1 : ℂ) else -1) := by
  have entry (i j : Fin 2) :
      matZ i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
    fin_cases i <;> fin_cases j <;> simp [matZ]
  ext x y
  simp only [Gate.mat, onQubit, Matrix.of_apply, entry, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst y
    simp
  · rw [ite_eq_right h]
    split
    · rename_i away
      apply ite_eq_right
      intro hq
      apply h
      funext j
      by_cases hj : j = q
      · subst j
        exact hq
      · exact away j hj
    · rfl

-- The definition of controlled gates also covers c = t, where CZ is the identity.
private lemma cz_diag (c t : Fin n) :
    (Gate.CZ c t).mat = Matrix.diagonal (fun x =>
      if c = t then (1 : ℂ) else if x c = 0 then 1 else if x t = 0 then 1 else -1) := by
  ext x y
  simp only [Gate.mat, controlled, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : c = t
  · simp [h]
  by_cases hx : x c = 0
  · simp [h, hx]
  simp only [ite_eq_right h, ite_eq_right hx]
  exact congrArg (fun M : Op n => M x y) (z_diag t)

end PEqualBQP.Outside.L_fnd_31

open PEqualBQP PEqualBQP.Outside.L_fnd_31

theorem PEqualBQP.Outside.L_fnd_31 :
    (∀ (n : ℕ) (c t : Fin n), c ≠ t →
      (Gate.CZ c t).mat * (Gate.X c).mat * (Gate.CZ c t).mat =
        (Gate.X c).mat * (Gate.Z t).mat) ∧
    (∀ (n : ℕ) (c t q : Fin n),
      (Gate.CZ c t).mat * (Gate.Z q).mat * (Gate.CZ c t).mat = (Gate.Z q).mat) := by
  constructor
  · intro n c t h
    rw [cz_diag, z_diag]
    ext x y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [ite_eq_right h, Gate.mat, onQubit, Matrix.of_apply]
    by_cases away : ∀ j, j ≠ c → x j = y j
    · -- A nonzero X entry flips the control and preserves the target.
      rw [ite_eq_left away, away t h.symm]
      generalize x c = a
      generalize y c = b
      fin_cases a <;> fin_cases b <;> simp [matX]
    · simp [away]
  · intro n c t q
    rw [cz_diag, z_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext x
    split_ifs <;> simp
