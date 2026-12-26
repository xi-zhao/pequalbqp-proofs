import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_deq_27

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

private lemma sqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

-- Exact phases for S, Z, S inverse and T inverse.
theorem two_t : matT * matT = matS := by
  have phase : omega * omega = Complex.I := by
    rw [← pow_two, omega, div_pow, sqrt_sq, add_sq, Complex.I_sq]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matT, matS, Matrix.mul_apply, Fin.sum_univ_two, phase]

theorem two_s : matS * matS = matZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matS, matZ, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

theorem six_t : matS * matZ = matSdg := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matS, matZ, matSdg, Matrix.mul_apply, Fin.sum_univ_two]

theorem seven_t : matT * matSdg = matTdg := by
  have phase : omega * (-Complex.I) = star omega := by
    simp [omega, div_eq_mul_inv]
    ring_nf
    rw [Complex.I_sq]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matT, matTdg, matSdg, Matrix.mul_apply, Fin.sum_univ_two, phase]

theorem hzh : matH * (matZ * matH) = matX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matH, matZ, matX, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv] <;>
    ring_nf <;> rw [inv_pow, sqrt_sq] <;> norm_num

theorem four_t : matT * (matT * (matT * matT)) = matZ := by
  rw [two_t, ← mul_assoc, two_t, two_s]

theorem conjugate :
    matH * (matT * (matT * (matT * (matT * matH)))) = matX := by
  rw [← mul_assoc matT matT, ← mul_assoc matT matT, two_t, ← mul_assoc matS matS,
    two_s, hzh]

end PEqualBQP.Outside.L_deq_27

open PEqualBQP PEqualBQP.Outside.L_deq_27

theorem PEqualBQP.Outside.L_deq_27 :
    ∀ (n : ℕ) (q : Fin n) (g : Gate n),
      (g = .H q ∨ g = .S q ∨ g = .Sdg q ∨ g = .T q ∨ g = .Tdg q ∨ g = .X q ∨ g = .Z q) →
      ∃ C : Circuit n, (∀ h ∈ C, h = .H q ∨ h = .T q) ∧ Circuit.mat C = g.mat := by
  intro n q g hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[.H q], by simp, by simp [Circuit.mat]⟩
  · refine ⟨[.T q, .T q], by simp, ?_⟩
    simp only [Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one, Gate.mat, lift_mul, two_t]
  · refine ⟨[.T q, .T q, .T q, .T q, .T q, .T q], by simp, ?_⟩
    simp only [Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one, Gate.mat, lift_mul]
    rw [four_t, ← mul_assoc, two_t, six_t]
  · exact ⟨[.T q], by simp, by simp [Circuit.mat]⟩
  · refine ⟨[.T q, .T q, .T q, .T q, .T q, .T q, .T q], by simp, ?_⟩
    simp only [Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one, Gate.mat, lift_mul]
    rw [four_t, ← mul_assoc matT matT matZ, two_t, six_t, seven_t]
  · refine ⟨[.H q, .T q, .T q, .T q, .T q, .H q], by simp, ?_⟩
    simp only [Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one, Gate.mat, lift_mul, conjugate]
  · refine ⟨[.T q, .T q, .T q, .T q], by simp, ?_⟩
    simp only [Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one, Gate.mat, lift_mul, four_t]
