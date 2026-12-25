import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_deq_12

open PEqualBQP

private def e1 : Fin 2 ≃ Bits 1 where
  toFun b := fun _ => b
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i; rfl

private lemma onQubit_reindex (q : Fin 1) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (onQubit q A).submatrix e1 e1 = A := by
  fin_cases q
  ext i j
  simp only [Matrix.submatrix_apply, onQubit, Matrix.of_apply, e1, Equiv.coe_fn_mk]
  have hall : ∀ k : Fin 1, k ≠ ⟨0, by decide⟩ → (fun _ : Fin 1 => i) k = (fun _ : Fin 1 => j) k := by
    intro k hk; fin_cases k; exact absurd rfl hk
  simp [hall]

private lemma det_onQubit0 (q : Fin 1) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.det (onQubit q A) = Matrix.det A := by
  rw [← Matrix.det_submatrix_equiv_self e1 (onQubit q A), onQubit_reindex]

private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma omega_pow_four : omega ^ 4 = -1 := by
  have h2 : omega ^ 2 = Complex.I := by
    unfold omega
    rw [div_pow, sqrt2_sq]
    have h1 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
      ring_nf
      simp [Complex.I_sq]
    rw [h1]
    ring
  calc omega ^ 4 = (omega ^ 2) ^ 2 := by ring
    _ = Complex.I ^ 2 := by rw [h2]
    _ = -1 := Complex.I_sq

private lemma star_omega_pow_four : (star omega) ^ 4 = -1 := by
  calc (star omega) ^ 4 = star (omega ^ 4) := by rw [star_pow]
    _ = star (-1 : ℂ) := by rw [omega_pow_four]
    _ = -1 := by simp

private lemma det_matH : Matrix.det matH = -1 := by
  rw [Matrix.det_fin_two]
  simp only [matH, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    simpa only [pow_two] using sqrt2_sq
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hs; norm_num at hs
  field_simp [hne]
  rw [sq_sqrt2]
  ring
  where sq_sqrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := sqrt2_sq

private lemma det_gate_pow_four (g : Gate 1) :
    (Matrix.det g.mat) ^ 4 = if g.isT then -1 else 1 := by
  cases g with
  | H q =>
    fin_cases q
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ite_false, det_onQubit0, det_matH]
    norm_num
  | S q =>
    fin_cases q
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ite_false, det_onQubit0,
      Matrix.det_fin_two, matS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, one_mul]
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  | Sdg q =>
    fin_cases q
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ite_false, det_onQubit0,
      Matrix.det_fin_two, matSdg, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, one_mul]
    calc (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  | T q =>
    fin_cases q
    simp only [Gate.mat, Gate.isT, ite_true, det_onQubit0,
      Matrix.det_fin_two, matT, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, one_mul]
    exact omega_pow_four
  | Tdg q =>
    fin_cases q
    simp only [Gate.mat, Gate.isT, ite_true, det_onQubit0,
      Matrix.det_fin_two, matTdg, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, one_mul]
    exact star_omega_pow_four
  | X q =>
    fin_cases q
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ite_false, det_onQubit0,
      Matrix.det_fin_two, matX, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  | Z q =>
    fin_cases q
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ite_false, det_onQubit0,
      Matrix.det_fin_two, matZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  | CNOT c t =>
    fin_cases c; fin_cases t
    have h1 : (Gate.CNOT (0 : Fin 1) 0).mat = 1 := by
      ext x y; simp [Gate.mat, controlled, Matrix.one_apply]
    simp [h1, Gate.isT]
  | CZ c t =>
    fin_cases c; fin_cases t
    have h1 : (Gate.CZ (0 : Fin 1) 0).mat = 1 := by
      ext x y; simp [Gate.mat, controlled, Matrix.one_apply]
    simp [h1, Gate.isT]

private lemma foldl_det_pow_four (C : Circuit 1) (M : Op 1) :
    (Matrix.det (C.foldl (fun U g => g.mat * U) M)) ^ 4 =
      (-1 : ℂ) ^ C.tCount * (Matrix.det M) ^ 4 := by
  induction C generalizing M with
  | nil => simp [Circuit.tCount]
  | cons g C ih =>
    simp only [List.foldl_cons, Circuit.tCount, List.countP_cons]
    rw [ih (g.mat * M), Matrix.det_mul, mul_pow, det_gate_pow_four g]
    cases h : g.isT <;> simp [Circuit.tCount, pow_succ] <;> ring

private lemma circuit_det_pow_four (C : Circuit 1) :
    (Matrix.det C.mat) ^ 4 = (-1 : ℂ) ^ C.tCount := by
  have h := foldl_det_pow_four C 1
  simpa [Circuit.mat] using h

end PEqualBQP.Outside.L_deq_12

theorem PEqualBQP.Outside.L_deq_12 :
    ∀ C : PEqualBQP.Circuit 1,
      PEqualBQP.Circuit.mat C = (PEqualBQP.Gate.T (0 : Fin 1)).mat →
      PEqualBQP.Circuit.tCount C % 2 = 1 := by
  intro C hC
  have h1 : (Matrix.det C.mat) ^ 4 = (-1 : ℂ) ^ C.tCount :=
    PEqualBQP.Outside.L_deq_12.circuit_det_pow_four C
  have h2 : (Matrix.det (PEqualBQP.Gate.T (0 : Fin 1)).mat) ^ 4 = -1 := by
    simpa [PEqualBQP.Gate.isT] using
      PEqualBQP.Outside.L_deq_12.det_gate_pow_four (PEqualBQP.Gate.T (0 : Fin 1))
  rw [hC, h2] at h1
  by_contra hne
  have heven : C.tCount % 2 = 0 := by omega
  have hdiv : 2 ∣ C.tCount := Nat.dvd_of_mod_eq_zero heven
  rcases hdiv with ⟨k, hk⟩
  rw [hk, pow_mul] at h1
  norm_num at h1
