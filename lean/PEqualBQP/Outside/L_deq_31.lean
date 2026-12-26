import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_deq_31

-- Separate the two control sectors. Each block acts on wire 1.
abbrev M := Matrix (Fin 2) (Fin 2) ℂ

def blocks (A B : M) : Op 2 :=
  Matrix.of fun x y => if x 0 = y 0 then
    if x 0 = 0 then A (x 1) (y 1) else B (x 1) (y 1)
  else 0

private lemma sum_four (f : Bits 2 → ℂ) :
    (∑ z, f z) = (f ![0, 0] + f ![0, 1]) + (f ![1, 0] + f ![1, 1]) := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm f, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

theorem block_mul (A B C D : M) :
    blocks A B * blocks C D = blocks (A * C) (B * D) := by
  ext x y
  rw [Matrix.mul_apply, sum_four]
  simp only [blocks, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize x 0 = a
  generalize y 0 = b
  fin_cases a <;> fin_cases b <;> simp

theorem target (A : M) : onQubit (1 : Fin 2) A = blocks A A := by
  ext x y
  simp [onQubit, Fin.forall_fin_two, blocks]

theorem ctrl (A : M) : controlled (0 : Fin 2) 1 A = blocks 1 A := by
  ext x y
  simp [controlled, blocks, Matrix.one_apply, funext_iff, Fin.forall_fin_two]
  generalize x 0 = a
  generalize y 0 = b
  fin_cases a <;> fin_cases b <;> simp

private theorem sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem conjugate : star omega = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
  simp [omega, sub_eq_add_neg]

-- On control zero the basis changes cancel exactly.
theorem idle : matSdg * (matH * (matTdg * (1 * (matT * (matH * matS))))) = 1 := by
  have phase : star omega * omega = 1 := by
    rw [conjugate, omega, div_mul_div_comm, ← pow_two, sq]
    rw [show (1 - Complex.I) * (1 + Complex.I) = 1 - Complex.I ^ 2 by ring, Complex.I_sq]
    norm_num
  have t : matTdg * matT = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matTdg, matT, Matrix.mul_apply, Fin.sum_univ_two]
    exact phase
  have h : matH * matH = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matH, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> norm_num [sq]
  rw [one_mul, ← mul_assoc matTdg, t, one_mul, ← mul_assoc matH, h, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matSdg, matS, Matrix.mul_apply, Fin.sum_univ_two]

-- On control one the same changes of basis send X to H, with no residual phase.
set_option maxHeartbeats 900000 in
theorem active :
    matSdg * (matH * (matTdg * (matX * (matT * (matH * matS))))) = matH := by
  have pos : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matSdg, matH, matTdg, matX, matT, matS, Matrix.mul_apply, Fin.sum_univ_two, conjugate] <;>
    unfold omega <;> field_simp <;> ring_nf <;> norm_num [sq, Complex.I_sq]

end PEqualBQP.Outside.L_deq_31

open PEqualBQP PEqualBQP.Outside.L_deq_31

theorem PEqualBQP.Outside.L_deq_31 :
    ∃ C : Circuit 2, C.mat = controlled (0 : Fin 2) (1 : Fin 2) matH ∧ C.tCount ≤ 2 := by
  refine ⟨[.S 1, .H 1, .T 1, .CNOT 0 1, .Tdg 1, .H 1, .Sdg 1], ?_, by decide⟩
  simp only [Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one, Gate.mat,
    target, ctrl, block_mul, idle, active]
