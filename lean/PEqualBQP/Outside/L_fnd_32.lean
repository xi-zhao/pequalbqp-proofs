import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_32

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

theorem lift_scalar (a : ℂ) : onQubit q (a • 1) = a • (1 : Op n) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [onQubit]
  · simp only [onQubit, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_right h,
      smul_zero]
    split
    · rename_i away
      have neq : x q ≠ y q := fun hq => h (funext fun j => by
        by_cases hj : j = q
        · subst j
          exact hq
        · exact away j hj)
      rw [ite_eq_right neq, smul_zero]
    · rfl

theorem lift_cube (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit q A ^ 3 = onQubit q (A ^ 3) := by
  simp only [pow_succ, pow_zero, one_mul, lift_mul]

-- Pull out all three Hadamard factors before the finite matrix calculation.
theorem hs_cube : (matH * matS) ^ 3 = omega • 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 1, -Complex.I]
  have hs : matH * matS = (Real.sqrt 2 : ℂ)⁻¹ • A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matH, matS, Matrix.mul_apply, Fin.sum_univ_two, A, div_eq_mul_inv]
  have cube : A ^ 3 = (2 * (1 + Complex.I)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [pow_succ, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I] <;> ring_nf
    simp [Complex.I_sq]
    ring
  have sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hs, smul_pow, cube, smul_smul, inv_pow, pow_succ, sq, omega, mul_inv]
  congr 1
  ring

-- Reversing the word is transposition, since both factors are symmetric.
theorem sh_cube : (matS * matH) ^ 3 = omega • 1 := by
  have ht : matH.transpose = matH := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have st : matS.transpose = matS := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simpa only [Matrix.transpose_pow, Matrix.transpose_mul, ht, st,
    Matrix.transpose_smul, Matrix.transpose_one] using congrArg Matrix.transpose hs_cube

end PEqualBQP.Outside.L_fnd_32

open PEqualBQP PEqualBQP.Outside.L_fnd_32

theorem PEqualBQP.Outside.L_fnd_32 :
    ∀ (n : ℕ) (q : Fin n),
      ((Gate.H q).mat * (Gate.S q).mat) ^ 3 = omega • (1 : Op n) ∧
      Circuit.mat [Gate.H q, Gate.S q, Gate.H q, Gate.S q, Gate.H q, Gate.S q] =
        omega • (1 : Op n) := by
  intro n q
  constructor
  · rw [Gate.mat, Gate.mat, lift_mul, lift_cube, hs_cube, lift_scalar]
  · have sh : ((Gate.S q).mat * (Gate.H q).mat) ^ 3 = omega • (1 : Op n) := by
      rw [Gate.mat, Gate.mat, lift_mul, lift_cube, sh_cube, lift_scalar]
    simpa only [Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one, pow_succ, pow_zero,
      one_mul, mul_assoc] using sh
