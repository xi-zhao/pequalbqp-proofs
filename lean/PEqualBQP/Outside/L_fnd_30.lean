import Mathlib.Tactic.FinCases
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_30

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

end PEqualBQP.Outside.L_fnd_30

open PEqualBQP PEqualBQP.Outside.L_fnd_30

theorem PEqualBQP.Outside.L_fnd_30 :
    ∀ (n : ℕ) (c t : Fin n),
      (Gate.CNOT c t).mat * (Gate.X t).mat = (Gate.X t).mat * (Gate.CNOT c t).mat ∧
      (Gate.CNOT c t).mat * (Gate.Z c).mat = (Gate.Z c).mat * (Gate.CNOT c t).mat := by
  intro n c t
  by_cases hc : c = t
  · have self : (Gate.CNOT c t).mat = 1 := by
      ext x y
      simp [Gate.mat, controlled, hc, Matrix.one_apply]
    simp [self]
  -- The control bit selects a row of either the identity or the target flip.
  let B (x : Bits n) : Op n := if x c = 0 then 1 else (Gate.X t).mat
  have row (x y : Bits n) : (Gate.CNOT c t).mat x y = B x x y := by
    by_cases h : x c = 0 <;>
      simp [B, Gate.mat, controlled, onQubit, hc, h, Matrix.one_apply]
  have zero (x y : Bits n) (h : x c ≠ y c) : (Gate.X t).mat x y = 0 := by
    have off : ¬ (∀ j, j ≠ t → x j = y j) := fun a => h (a c hc)
    simp [Gate.mat, onQubit, off]
  constructor
  · ext x y
    calc
      _ = (B x * (Gate.X t).mat) x y := by simp only [Matrix.mul_apply, row]
      _ = ((Gate.X t).mat * B x) x y := by unfold B; split <;> simp
      _ = _ := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro z _
        rw [row z]
        by_cases h : x c = z c
        · simp [B, h]
        · simp [zero x z h]
  · rw [z_diag]
    ext x y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : x c = y c
    · rw [h, mul_comm]
    · have hxy : x ≠ y := fun e => h (congrFun e c)
      have vanishes : (Gate.CNOT c t).mat x y = 0 := by
        rw [row]
        unfold B
        split
        · exact Matrix.one_apply_ne hxy
        · exact zero x y h
      simp [vanishes]
