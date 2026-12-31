import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_deq_39
open PEqualBQP PEqualBQP.UniformLanguages

theorem lift_mul {n : ℕ} (q : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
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

lemma sum_bits_eq_update {n : ℕ} (q : Fin n) (x : Bits n) (f : Bits n → ℂ)
    (hf : ∀ z, (¬ ∀ j, j ≠ q → z j = x j) → f z = 0) :
    ∑ z : Bits n, f z = f (Function.update x q 0) + f (Function.update x q 1) := by
  have hne : Function.update x q 0 ≠ Function.update x q 1 := by
    intro h
    have hq := congrFun h q
    simp at hq
  rw [← Finset.sum_subset (Finset.subset_univ
    ({Function.update x q 0, Function.update x q 1} : Finset (Bits n)))]
  · exact Finset.sum_pair hne
  · intro z _ hz
    apply hf
    intro hall
    apply hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    generalize hzq : z q = a
    fin_cases a
    · left
      funext j
      by_cases hj : j = q
      · subst hj; simpa using hzq
      · rw [Function.update_of_ne hj]; exact hall j hj
    · right
      funext j
      by_cases hj : j = q
      · subst hj; simpa using hzq
      · rw [Function.update_of_ne hj]; exact hall j hj

lemma onQubit_mulVec {n : ℕ} (q : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Amp n) (x : Bits n) :
    Matrix.mulVec (onQubit q g) v x =
      g (x q) 0 * v (Function.update x q 0) + g (x q) 1 * v (Function.update x q 1) := by
  rw [Matrix.mulVec, dotProduct, sum_bits_eq_update q x]
  · have h0 : ∀ j, j ≠ q → x j = Function.update x q 0 j :=
      fun j hj => (Function.update_of_ne hj _ _).symm
    have h1 : ∀ j, j ≠ q → x j = Function.update x q 1 j :=
      fun j hj => (Function.update_of_ne hj _ _).symm
    simp only [onQubit, Matrix.of_apply, Function.update_self, ite_eq_left h0, ite_eq_left h1]
  · intro z hz
    have hxz : ¬ ∀ j, j ≠ q → x j = z j := fun h => hz (fun j hj => (h j hj).symm)
    simp [onQubit, hxz]

lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

lemma Z_mulVec {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.Z q).mat.mulVec v x = if x q = 0 then v x else - v x := by
  change Matrix.mulVec (onQubit q matZ) v x = _
  rw [onQubit_mulVec]
  rcases fin2_cases (x q) with h | h
  · have e : Function.update x q 0 = x := by rw [← h]; exact Function.update_eq_self q x
    rw [h, e]; simp [matZ]
  · have e : Function.update x q 1 = x := by rw [← h]; exact Function.update_eq_self q x
    rw [h, e]; simp [matZ]

lemma X_mulVec {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.X q).mat.mulVec v x =
      if x q = 0 then v (Function.update x q 1) else v (Function.update x q 0) := by
  change Matrix.mulVec (onQubit q matX) v x = _
  rw [onQubit_mulVec]
  rcases fin2_cases (x q) with h | h
  · rw [h]; simp [matX]
  · rw [h]; simp [matX]

lemma CNOT_mulVec {n : ℕ} (c t : Fin n) (hct : c ≠ t) (v : Amp n) (x : Bits n) :
    (Gate.CNOT c t).mat.mulVec v x =
      if x c = 0 then v x else (Gate.X t).mat.mulVec v x := by
  by_cases h : x c = 0
  · rw [if_pos h]
    simp only [Gate.mat, controlled, Matrix.mulVec, dotProduct, Matrix.of_apply, if_neg hct, if_pos h]
    simp
  · rw [if_neg h]
    simp only [Gate.mat, controlled, Matrix.mulVec, dotProduct, Matrix.of_apply, if_neg hct, if_neg h,
      onQubit]


lemma rnand_mulVec {w : ℕ} (g : Nand w) (ψ : Amp w) (y : Bits w) :
    (QGate.rnand g).mat.mulVec ψ y = ψ (g.toggle y) := by
  have e : ∀ x, (y = g.toggle x) ↔ (x = g.toggle y) := fun x =>
    ⟨fun h => by rw [h, g.toggle_involutive], fun h => by rw [h, g.toggle_involutive]⟩
  simp only [Matrix.mulVec, dotProduct, QGate.mat, Matrix.of_apply, ket, Nand.perm,
    Function.Involutive.coe_toPerm, e, ite_mul, one_mul, zero_mul]
  simp

lemma qH {w : ℕ} (q : Fin w) : (QGate.H q).mat = onQubit q matH := rfl
lemma qT {w : ℕ} (q : Fin w) : (QGate.T q).mat = onQubit q matT := rfl
lemma qC {w : ℕ} (c t : Fin w) : (QGate.CNOT c t).mat = (Gate.CNOT c t).mat := rfl

end PEqualBQP.Outside.L_deq_39

open PEqualBQP PEqualBQP.UniformLanguages PEqualBQP.Outside.L_deq_39

theorem PEqualBQP.Outside.L_deq_39 : ∀ (w : ℕ) (a d : Fin w) (h : a ≠ d), ∃ gs : List (PEqualBQP.UniformLanguages.QGate w), gs.length ≤ 7 ∧ (∀ g ∈ gs, (∃ q : Fin w, g = .H q) ∨ (∃ q : Fin w, g = .T q) ∨ (∃ c t : Fin w, g = .CNOT c t)) ∧ ∀ ψ : PEqualBQP.Amp w, PEqualBQP.UniformLanguages.runQ gs ψ = (PEqualBQP.UniformLanguages.QGate.rnand ⟨a, a, d, h, h⟩).mat.mulVec ψ := by
  intro w a d h
  refine ⟨[QGate.CNOT a d, QGate.H d, QGate.T d, QGate.T d, QGate.T d, QGate.T d, QGate.H d],
    by simp, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro ψ
    have key : ∀ v : Amp w,
        (onQubit d matH).mulVec ((onQubit d matT).mulVec ((onQubit d matT).mulVec
          ((onQubit d matT).mulVec ((onQubit d matT).mulVec ((onQubit d matH).mulVec v))))) =
        (Gate.X d).mat.mulVec v := by
      intro v
      simp only [Matrix.mulVec_mulVec, lift_mul, conjugate, Gate.mat]
    funext y
    rw [rnand_mulVec]
    simp only [runQ, List.foldl_cons, List.foldl_nil, qH, qT, qC]
    rw [key]
    simp only [Nand.toggle, Nand.value]
    rw [X_mulVec]
    rcases fin2_cases (y d) with hd | hd <;> rcases fin2_cases (y a) with ha | ha <;>
      simp [hd, ha, CNOT_mulVec a d h, X_mulVec, Function.update_apply, h, Ne.symm h]
