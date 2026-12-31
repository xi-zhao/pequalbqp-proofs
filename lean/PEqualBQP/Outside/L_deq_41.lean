import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_deq_41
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

private lemma sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma omega_sq : omega ^ 2 = Complex.I := by
  rw [omega, div_pow, sqrt2_sq, add_sq, Complex.I_sq]
  ring

private lemma omega_four : omega ^ 4 = -1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, omega_sq, Complex.I_sq]

private lemma omega_eight : omega ^ 8 = 1 := by
  rw [show 8 = 4 * 2 from rfl, pow_mul, omega_four]
  norm_num

private lemma star_omega : star omega = omega ^ 7 := by
  have h7 : omega ^ 7 = -(Complex.I * omega) := by
    rw [show 7 = 4 + 2 + 1 from rfl, pow_add, pow_add, omega_four, omega_sq, pow_one]
    ring
  rw [h7, omega, Complex.star_def, map_div₀, Complex.conj_ofReal, map_add, map_one,
    Complex.conj_I, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination ((Real.sqrt 2 : ℂ))⁻¹ * Complex.I_sq

private lemma omega_pow_mod (k : ℕ) : omega ^ k = omega ^ (k % 8) := by
  conv_lhs => rw [← Nat.div_add_mod k 8, pow_add, pow_mul, omega_eight, one_pow, one_mul]


private lemma I_eq : Complex.I = omega ^ 2 := omega_sq.symm

private lemma wred (k : ℕ) : omega ^ (k + 4) = - omega ^ k := by
  rw [pow_add, omega_four]; ring

private lemma w4 : omega ^ 4 = -1 := by
  rw [show 4 = 0 + 4 * 1 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w5 : omega ^ 5 = -(omega) := by
  rw [show 5 = 1 + 4 * 1 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w6 : omega ^ 6 = -(omega ^ 2) := by
  rw [show 6 = 2 + 4 * 1 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w7 : omega ^ 7 = -(omega ^ 3) := by
  rw [show 7 = 3 + 4 * 1 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w8 : omega ^ 8 = 1 := by
  rw [show 8 = 0 + 4 * 2 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w9 : omega ^ 9 = omega := by
  rw [show 9 = 1 + 4 * 2 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w10 : omega ^ 10 = omega ^ 2 := by
  rw [show 10 = 2 + 4 * 2 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w11 : omega ^ 11 = omega ^ 3 := by
  rw [show 11 = 3 + 4 * 2 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w12 : omega ^ 12 = -1 := by
  rw [show 12 = 0 + 4 * 3 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w13 : omega ^ 13 = -(omega) := by
  rw [show 13 = 1 + 4 * 3 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w14 : omega ^ 14 = -(omega ^ 2) := by
  rw [show 14 = 2 + 4 * 3 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w15 : omega ^ 15 = -(omega ^ 3) := by
  rw [show 15 = 3 + 4 * 3 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w16 : omega ^ 16 = 1 := by
  rw [show 16 = 0 + 4 * 4 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w17 : omega ^ 17 = omega := by
  rw [show 17 = 1 + 4 * 4 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w18 : omega ^ 18 = omega ^ 2 := by
  rw [show 18 = 2 + 4 * 4 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w19 : omega ^ 19 = omega ^ 3 := by
  rw [show 19 = 3 + 4 * 4 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w20 : omega ^ 20 = -1 := by
  rw [show 20 = 0 + 4 * 5 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w21 : omega ^ 21 = -(omega) := by
  rw [show 21 = 1 + 4 * 5 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w22 : omega ^ 22 = -(omega ^ 2) := by
  rw [show 22 = 2 + 4 * 5 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w23 : omega ^ 23 = -(omega ^ 3) := by
  rw [show 23 = 3 + 4 * 5 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w24 : omega ^ 24 = 1 := by
  rw [show 24 = 0 + 4 * 6 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w25 : omega ^ 25 = omega := by
  rw [show 25 = 1 + 4 * 6 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w26 : omega ^ 26 = omega ^ 2 := by
  rw [show 26 = 2 + 4 * 6 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w27 : omega ^ 27 = omega ^ 3 := by
  rw [show 27 = 3 + 4 * 6 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w28 : omega ^ 28 = -1 := by
  rw [show 28 = 0 + 4 * 7 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w29 : omega ^ 29 = -(omega) := by
  rw [show 29 = 1 + 4 * 7 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w30 : omega ^ 30 = -(omega ^ 2) := by
  rw [show 30 = 2 + 4 * 7 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w31 : omega ^ 31 = -(omega ^ 3) := by
  rw [show 31 = 3 + 4 * 7 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma isq : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, sqrt2_sq]; norm_num


def flipIf {n : ℕ} (c t : Fin n) (x : Bits n) : Bits n :=
  if x c = 1 then Function.update x t (1 - x t) else x

lemma mv_T {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (onQubit q matT).mulVec v x = (if x q = 1 then omega else 1) * v x := by
  rw [onQubit_mulVec]
  rcases fin2_cases (x q) with h | h
  · have e : Function.update x q 0 = x := by rw [← h]; exact Function.update_eq_self q x
    rw [h, e]; simp [matT]
  · have e : Function.update x q 1 = x := by rw [← h]; exact Function.update_eq_self q x
    rw [h, e]; simp [matT]

lemma mv_CNOT {n : ℕ} (c t : Fin n) (hct : c ≠ t) (v : Amp n) (x : Bits n) :
    (Gate.CNOT c t).mat.mulVec v x = v (flipIf c t x) := by
  rw [CNOT_mulVec c t hct]
  rcases fin2_cases (x c) with hc | hc
  · simp [flipIf, hc]
  · rw [X_mulVec]
    rcases fin2_cases (x t) with ht | ht
    · simp [flipIf, hc, ht]
    · simp [flipIf, hc, ht]

section put
variable {w : ℕ} {a b d : Fin w}

def put (a b d : Fin w) (y : Bits w) (u v t : Fin 2) : Bits w :=
  Function.update (Function.update (Function.update y a u) b v) d t

lemma put_a (hab : a ≠ b) (had : a ≠ d) (y : Bits w) (u v t : Fin 2) :
    put a b d y u v t a = u := by
  simp [put, Function.update_apply, hab, had]

lemma put_b (hbd : b ≠ d) (y : Bits w) (u v t : Fin 2) :
    put a b d y u v t b = v := by
  simp [put, Function.update_apply, hbd]

lemma put_d (y : Bits w) (u v t : Fin 2) :
    put a b d y u v t d = t := by
  simp [put]

lemma upd_d (y : Bits w) (u v t t' : Fin 2) :
    Function.update (put a b d y u v t) d t' = put a b d y u v t' := by
  simp [put]

lemma upd_b (hbd : b ≠ d) (y : Bits w) (u v t v' : Fin 2) :
    Function.update (put a b d y u v t) b v' = put a b d y u v' t := by
  funext j
  simp only [put, Function.update_apply]
  by_cases h1 : j = b
  · subst h1; simp [hbd]
  · simp [h1]

lemma upd_a (hab : a ≠ b) (had : a ≠ d) (y : Bits w) (u v t u' : Fin 2) :
    Function.update (put a b d y u v t) a u' = put a b d y u' v t := by
  funext j
  simp only [put, Function.update_apply]
  by_cases h1 : j = a
  · subst h1; simp [hab, had]
  · simp [h1]

lemma put_self (y : Bits w) : put a b d y (y a) (y b) (y d) = y := by
  funext j
  simp only [put, Function.update_apply]
  split_ifs with h1 h2 h3 <;> subst_vars <;> rfl

end put

def rmac {w : ℕ} (a b d : Fin w) : List (QGate w) :=
  [QGate.H d, QGate.T a, QGate.T b, QGate.T d, QGate.T d, QGate.T d, QGate.T d, QGate.T d, QGate.CNOT a b, QGate.T b, QGate.T b, QGate.T b, QGate.T b, QGate.T b, QGate.T b, QGate.T b, QGate.CNOT b d, QGate.T d, QGate.CNOT a d, QGate.T d, QGate.T d, QGate.T d, QGate.T d, QGate.T d, QGate.T d, QGate.T d, QGate.CNOT b d, QGate.T d, QGate.T d, QGate.T d, QGate.T d, QGate.T d, QGate.T d, QGate.T d, QGate.CNOT a b, QGate.CNOT a d, QGate.H d]

lemma rmac_len {w : ℕ} (a b d : Fin w) : (rmac a b d).length ≤ 37 := by
  simp [rmac]

lemma rmac_mem {w : ℕ} (a b d : Fin w) : ∀ h ∈ rmac a b d,
    (∃ q : Fin w, h = .H q) ∨ (∃ q : Fin w, h = .T q) ∨ (∃ c t : Fin w, h = .CNOT c t) := by
  intro h hh
  simp only [rmac, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma rmac_run {w : ℕ} (a b d : Fin w) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ψ : Amp w) (y : Bits w) (u v t : Fin 2) :
    runQ (rmac a b d) ψ (put a b d y u v t) =
      ψ (put a b d y u v (t + (1 - u * v))) := by
  have pa := put_a (b := b) (d := d) hab had
  have pb := put_b (a := a) (b := b) (d := d) hbd
  have pd := put_d (a := a) (b := b) (d := d)
  have ud := upd_d (a := a) (b := b) (d := d)
  have ub := upd_b (a := a) (b := b) (d := d) hbd
  have ua := upd_a (a := a) (b := b) (d := d) hab had
  simp only [runQ, rmac, List.foldl_cons, List.foldl_nil, qH, qT, qC]
  simp only [onQubit_mulVec d matH, mv_T, mv_CNOT a b hab, mv_CNOT b d hbd, mv_CNOT a d had]
  fin_cases u <;> fin_cases v <;> fin_cases t <;>
    simp (config := { decide := true }) [flipIf, pa, pb, pd, ud, ub, ua, matH] <;>
    (try ring_nf) <;>
    (try simp only [w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, isq]) <;>
    (try ring_nf) <;> (try simp only [w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, isq]) <;>
    (try ring_nf) <;> first | done | (norm_num; done)

theorem deq39 : ∀ (w : ℕ) (a d : Fin w) (h : a ≠ d), ∃ gs : List (PEqualBQP.UniformLanguages.QGate w), gs.length ≤ 7 ∧ (∀ g ∈ gs, (∃ q : Fin w, g = .H q) ∨ (∃ q : Fin w, g = .T q) ∨ (∃ c t : Fin w, g = .CNOT c t)) ∧ ∀ ψ : PEqualBQP.Amp w, PEqualBQP.UniformLanguages.runQ gs ψ = (PEqualBQP.UniformLanguages.QGate.rnand ⟨a, a, d, h, h⟩).mat.mulVec ψ := by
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

lemma rnand_ne {w : ℕ} (g : Nand w) (hab : g.a ≠ g.b) (ψ : Amp w) :
    runQ (rmac g.a g.b g.dst) ψ = (QGate.rnand g).mat.mulVec ψ := by
  funext x
  rw [rnand_mulVec]
  have h := rmac_run g.a g.b g.dst hab g.a_ne g.b_ne ψ x (x g.a) (x g.b) (x g.dst)
  rw [put_self] at h
  rw [h]
  congr 1
  simp [Nand.toggle, Nand.value, put, Function.update_eq_self]

lemma gate_compile {w : ℕ} (g : QGate w) : ∃ l : List (QGate w), l.length ≤ 37 ∧
    (∀ h ∈ l, (∃ q : Fin w, h = .H q) ∨ (∃ q : Fin w, h = .T q) ∨
      (∃ c t : Fin w, h = .CNOT c t)) ∧
    ∀ ψ : Amp w, runQ l ψ = g.mat.mulVec ψ := by
  cases g with
  | rnand g =>
    by_cases hab : g.a = g.b
    · rcases g with ⟨a, b, d, ha, hb⟩
      simp only at hab
      subst hab
      obtain ⟨l, hl, hm, hr⟩ := deq39 w a d ha
      exact ⟨l, by omega, hm, hr⟩
    · exact ⟨rmac g.a g.b g.dst, rmac_len _ _ _, rmac_mem _ _ _, rnand_ne g hab⟩
  | H q => exact ⟨[QGate.H q], by simp, by simp, fun ψ => rfl⟩
  | T q => exact ⟨[QGate.T q], by simp, by simp, fun ψ => rfl⟩
  | CNOT c t => exact ⟨[QGate.CNOT c t], by simp, by simp, fun ψ => rfl⟩

end PEqualBQP.Outside.L_deq_41

theorem PEqualBQP.Outside.L_deq_41 : ∀ (w : ℕ) (gs : List (PEqualBQP.UniformLanguages.QGate w)), ∃ gs' : List (PEqualBQP.UniformLanguages.QGate w), gs'.length ≤ 37 * gs.length ∧ (∀ h ∈ gs', (∃ q : Fin w, h = .H q) ∨ (∃ q : Fin w, h = .T q) ∨ (∃ c t : Fin w, h = .CNOT c t)) ∧ ∀ ψ : PEqualBQP.Amp w, PEqualBQP.UniformLanguages.runQ gs' ψ = PEqualBQP.UniformLanguages.runQ gs ψ := by
  intro w gs
  induction gs with
  | nil => exact ⟨[], by simp, by simp, fun ψ => rfl⟩
  | cons g rest ih =>
    obtain ⟨l, hl, hm, hr⟩ := PEqualBQP.Outside.L_deq_41.gate_compile g
    obtain ⟨r, hrl, hrm, hrr⟩ := ih
    refine ⟨l ++ r, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      omega
    · intro h hh
      rw [List.mem_append] at hh
      rcases hh with hh | hh
      · exact hm h hh
      · exact hrm h hh
    · intro ψ
      have e1 := hr ψ
      have e2 := hrr (g.mat.mulVec ψ)
      simp only [PEqualBQP.UniformLanguages.runQ] at e1 e2 ⊢
      rw [List.foldl_append, e1, e2, List.foldl_cons]
