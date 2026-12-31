import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_deq_28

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


theorem single (g : Gate n)
    (hg : g = .H q ∨ g = .S q ∨ g = .Sdg q ∨ g = .T q ∨ g = .Tdg q ∨ g = .X q ∨ g = .Z q) :
    ∃ C : Circuit n, (∀ h ∈ C, h = .H q ∨ h = .T q) ∧ Circuit.mat C = g.mat := by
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

theorem hh : matH * matH = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matH, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv] <;>
    ring_nf <;> rw [inv_pow, sqrt_sq] <;> norm_num

theorem hxh : matH * (matX * matH) = matZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matH, matZ, matX, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv] <;>
    ring_nf <;> rw [inv_pow, sqrt_sq] <;> norm_num

theorem onQubit_one : onQubit q (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have : ¬ ((∀ j, j ≠ q → x j = y j) ∧ x q = y q) := by
      rintro ⟨h1, h2⟩
      apply hxy; funext j
      by_cases hj : j = q
      · subst hj; exact h2
      · exact h1 j hj
    by_cases h1 : ∀ j, j ≠ q → x j = y j
    · rw [if_pos h1, if_neg (fun h2 => this ⟨h1, h2⟩), if_neg hxy]
    · rw [if_neg h1, if_neg hxy]

/-- Row-wise choice on bit `c`. -/
def cond (c : Fin n) (P Q : Op n) : Op n :=
  Matrix.of fun x y => if x c = 0 then Q x y else P x y

theorem cond_mul (c : Fin n) (P Q R : Op n) : cond c P Q * R = cond c (P * R) (Q * R) := by
  ext x y
  simp only [cond, Matrix.mul_apply, Matrix.of_apply]
  by_cases h : x c = 0
  · simp only [h, if_true]
  · simp only [h, if_false]

theorem onQubit_cond (c t : Fin n) (hct : c ≠ t) (A : Matrix (Fin 2) (Fin 2) ℂ) (P Q : Op n) :
    onQubit t A * cond c P Q = cond c (onQubit t A * P) (onQubit t A * Q) := by
  ext x y
  simp only [cond, Matrix.mul_apply, Matrix.of_apply]
  by_cases h : x c = 0
  · rw [if_pos h]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases hz : ∀ j, j ≠ t → x j = z j
    · have : z c = 0 := (hz c hct).symm.trans h
      rw [if_pos this]
    · simp only [onQubit, Matrix.of_apply, if_neg hz, zero_mul]
  · rw [if_neg h]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases hz : ∀ j, j ≠ t → x j = z j
    · have : ¬ z c = 0 := by rw [← hz c hct]; exact h
      rw [if_neg this]
    · simp only [onQubit, Matrix.of_apply, if_neg hz, zero_mul]

theorem controlled_cond (c t : Fin n) (hct : c ≠ t) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    controlled c t g = cond c (onQubit t g) 1 := by
  ext x y
  simp only [controlled, cond, onQubit, Matrix.of_apply, Matrix.one_apply]
  rw [if_neg hct]

theorem cz_eq (c t : Fin n) (hct : c ≠ t) :
    onQubit t matH * (controlled c t matX * onQubit t matH) = controlled c t matZ := by
  rw [controlled_cond c t hct, controlled_cond c t hct, cond_mul, onQubit_cond c t hct,
    lift_mul, lift_mul, hxh, Matrix.one_mul, lift_mul, hh, onQubit_one]

end PEqualBQP.Outside.L_deq_28

open PEqualBQP PEqualBQP.Outside.L_deq_28

theorem PEqualBQP.Outside.L_deq_28 : ∀ (n : ℕ) (g : PEqualBQP.Gate n), ∃ C : PEqualBQP.Circuit n, (∀ h ∈ C, (∃ q, h = .H q) ∨ (∃ q, h = .T q) ∨ (∃ c t, h = .CNOT c t)) ∧ PEqualBQP.Circuit.mat C = g.mat := by
  intro n g
  have conv : ∀ (q : Fin n) (g : Gate n),
      (g = .H q ∨ g = .S q ∨ g = .Sdg q ∨ g = .T q ∨ g = .Tdg q ∨ g = .X q ∨ g = .Z q) →
      ∃ C : Circuit n, (∀ h ∈ C, (∃ q, h = .H q) ∨ (∃ q, h = .T q) ∨ (∃ c t, h = .CNOT c t)) ∧
        Circuit.mat C = g.mat := by
    intro q g hg
    obtain ⟨C, hC, hm⟩ := single q g hg
    refine ⟨C, fun h hh => ?_, hm⟩
    rcases hC h hh with e | e
    · exact Or.inl ⟨q, e⟩
    · exact Or.inr (Or.inl ⟨q, e⟩)
  cases g with
  | H q => exact conv q _ (by simp)
  | S q => exact conv q _ (by simp)
  | Sdg q => exact conv q _ (by simp)
  | T q => exact conv q _ (by simp)
  | Tdg q => exact conv q _ (by simp)
  | X q => exact conv q _ (by simp)
  | Z q => exact conv q _ (by simp)
  | CNOT c t =>
    refine ⟨[.CNOT c t], ?_, by simp [Circuit.mat]⟩
    intro h hh
    simp only [List.mem_singleton] at hh
    exact Or.inr (Or.inr ⟨c, t, hh⟩)
  | CZ c t =>
    by_cases hct : c = t
    · subst hct
      refine ⟨[], by simp, ?_⟩
      ext x y
      simp [Circuit.mat, Gate.mat, controlled, Matrix.one_apply]
    · refine ⟨[.H t, .CNOT c t, .H t], ?_, ?_⟩
      · intro h hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with e | e | e
        · exact Or.inl ⟨t, e⟩
        · exact Or.inr (Or.inr ⟨c, t, e⟩)
        · exact Or.inl ⟨t, e⟩
      · simp only [Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one, Gate.mat]
        exact cz_eq c t hct

