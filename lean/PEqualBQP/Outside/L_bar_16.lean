import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import PEqualBQP.Defs

open PEqualBQP

theorem PEqualBQP.Outside.L_bar_16 :
    ¬ ((Gate.CNOT (0 : Fin 2) (1 : Fin 2)).mat * (Gate.H (0 : Fin 2)).mat =
       (Gate.H (0 : Fin 2)).mat * (Gate.CNOT (0 : Fin 2) (1 : Fin 2)).mat) := by
  intro commute
  -- Compare the transition |00⟩ → |11⟩. Only H followed by CNOT can flip both bits.
  have entry := congrArg (fun U : Op 2 => U ![1, 1] 0) commute
  have sum_four (f : Bits 2 → ℂ) :
      (∑ z, f z) = (f ![0, 0] + f ![0, 1]) + (f ![1, 0] + f ![1, 1]) := by
    rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm f, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rfl
  have nonzero : (1 : ℂ) / (Real.sqrt 2 : ℂ) ≠ 0 :=
    div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne')
  apply nonzero
  simpa [Matrix.mul_apply, sum_four, Gate.mat, controlled, onQubit,
    matX, matH, funext_iff, Fin.forall_fin_two] using entry
