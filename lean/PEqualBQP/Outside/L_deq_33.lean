import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_deq_33.A

open PEqualBQP

lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

lemma row_single {n : ℕ} (M U : Op n) (x w y : Bits n) (h : ∀ z, z ≠ w → M x z = 0) :
    (M * U) x y = M x w * U w y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single w]
  · intro z _ hz
    rw [h z hz, zero_mul]
  · intro hw
    exact absurd (Finset.mem_univ w) hw

lemma row_diag {n : ℕ} (q : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ) (h01 : g 0 1 = 0)
    (h10 : g 1 0 = 0) (U : Op n) (x y : Bits n) :
    (onQubit q g * U) x y = g (x q) (x q) * U x y := by
  rw [row_single _ _ x x y]
  · simp [onQubit]
  · intro z hzx
    simp only [onQubit, Matrix.of_apply]
    split_ifs with h
    · have hq : x q ≠ z q := by
        intro hq
        apply hzx
        funext j
        by_cases hj : j = q
        · subst hj
          exact hq.symm
        · exact (h j hj).symm
      rcases fin2_cases (x q) with ha | ha <;> rcases fin2_cases (z q) with hb | hb <;>
        simp_all
    · rfl

def flipIf {n : ℕ} (c t : Fin n) (x : Bits n) : Bits n :=
  if x c = 1 then Function.update x t (1 - x t) else x

lemma row_cnot {n : ℕ} (c t : Fin n) (hct : c ≠ t) (U : Op n) (x y : Bits n) :
    (controlled c t matX * U) x y = U (flipIf c t x) y := by
  rw [row_single _ _ x (flipIf c t x) y]
  · rcases fin2_cases (x c) with hc | hc
    · simp [controlled, flipIf, hct, hc]
    · have hne : ∀ j, j ≠ t → x j = Function.update x t (1 - x t) j := by
        intro j hj
        simp [hj]
      have hf : flipIf c t x = Function.update x t (1 - x t) := by
        simp [flipIf, hc]
      have hc0 : ¬ (x c = 0) := by
        rw [hc]
        decide
      have hent : controlled c t matX x (Function.update x t (1 - x t)) = 1 := by
        simp only [controlled, Matrix.of_apply]
        rw [if_neg hct, if_neg hc0, if_pos hne, Function.update_self]
        rcases fin2_cases (x t) with ht | ht <;> rw [ht] <;> first | rfl | simp [matX]
      rw [hf, hent, one_mul]
  · intro z hz
    rcases fin2_cases (x c) with hc | hc
    · have hz' : z ≠ x := by simpa [flipIf, hc] using hz
      simp [controlled, hct, hc, Ne.symm hz']
    · simp only [flipIf, hc, if_true] at hz
      simp only [controlled, Matrix.of_apply, if_neg hct, hc]
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false]
      split_ifs with h
      · have hzt : z t = x t := by
          rcases fin2_cases (x t) with ht | ht <;> rcases fin2_cases (z t) with hz' | hz' <;>
            simp_all <;>
          · exfalso
            apply hz
            funext j
            by_cases hj : j = t
            · subst hj
              simp [hz', ht]
            · simp [Function.update_apply, hj, h j hj]
        rw [hzt]
        rcases fin2_cases (x t) with ht | ht <;> simp [ht, matX]
      · rfl

lemma row_T {n : ℕ} (q : Fin n) (U : Op n) (x y : Bits n) :
    ((Gate.T q).mat * U) x y = (if x q = 1 then omega else 1) * U x y := by
  show (onQubit q matT * U) x y = _
  rw [row_diag q matT (by simp [matT]) (by simp [matT])]
  rcases fin2_cases (x q) with h | h <;> simp [h, matT]

lemma row_Tdg {n : ℕ} (q : Fin n) (U : Op n) (x y : Bits n) :
    ((Gate.Tdg q).mat * U) x y = (if x q = 1 then star omega else 1) * U x y := by
  show (onQubit q matTdg * U) x y = _
  rw [row_diag q matTdg (by simp [matTdg]) (by simp [matTdg])]
  rcases fin2_cases (x q) with h | h <;> simp [h, matTdg]

lemma row_CNOT {n : ℕ} (c t : Fin n) (hct : c ≠ t) (U : Op n) (x y : Bits n) :
    ((Gate.CNOT c t).mat * U) x y = U (flipIf c t x) y :=
  row_cnot c t hct U x y

lemma sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma omega_sq : omega ^ 2 = Complex.I := by
  rw [omega, div_pow, sqrt2_sq, add_sq, Complex.I_sq]
  ring

lemma omega_four : omega ^ 4 = -1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, omega_sq, Complex.I_sq]

lemma omega_eight : omega ^ 8 = 1 := by
  rw [show 8 = 4 * 2 from rfl, pow_mul, omega_four]
  norm_num

lemma star_omega : star omega = omega ^ 7 := by
  have h7 : omega ^ 7 = -(Complex.I * omega) := by
    rw [show 7 = 4 + 2 + 1 from rfl, pow_add, pow_add, omega_four, omega_sq, pow_one]
    ring
  rw [h7, omega, Complex.star_def, map_div₀, Complex.conj_ofReal, map_add, map_one,
    Complex.conj_I, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination ((Real.sqrt 2 : ℂ))⁻¹ * Complex.I_sq

lemma omega_pow_mod (k : ℕ) : omega ^ k = omega ^ (k % 8) := by
  conv_lhs => rw [← Nat.div_add_mod k 8, pow_add, pow_mul, omega_eight, one_pow, one_mul]

lemma bits3_eq (x : Bits 3) : x = ![x 0, x 1, x 2] := by
  funext i
  fin_cases i <;> rfl

def C : Circuit 3 :=
  [Gate.T 0, Gate.T 1, Gate.T 2, Gate.CNOT 0 1, Gate.Tdg 1, Gate.CNOT 1 2, Gate.T 2,
    Gate.CNOT 0 2, Gate.Tdg 2, Gate.CNOT 0 1, Gate.CNOT 1 2, Gate.CNOT 0 2, Gate.Tdg 2,
    Gate.CNOT 0 2]

lemma C_tCount : Circuit.tCount C ≤ 7 := by
  decide

lemma C_mat : Circuit.mat C = ccz := by
  ext x y
  simp only [Circuit.mat, C, List.foldl_cons, List.foldl_nil]
  simp only [row_T, row_Tdg, row_CNOT, ne_eq, Fin.reduceEq, not_false_eq_true,
    Matrix.one_apply, ccz, Matrix.diagonal_apply]
  rw [bits3_eq x, bits3_eq y]
  generalize x 0 = a, x 1 = b, x 2 = c, y 0 = d, y 1 = e, y 2 = f
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    simp (config := { decide := true }) [flipIf, Function.update_apply, star_omega] <;>
    ring_nf <;>
    first
    | rfl
    | (rw [omega_pow_mod]; norm_num [omega_four])

end PEqualBQP.Outside.L_deq_33.A

namespace PEqualBQP.Outside.L_deq_33.B

open PEqualBQP

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma row_single {n : ℕ} (M U : Op n) (x w y : Bits n) (h : ∀ z, z ≠ w → M x z = 0) :
    (M * U) x y = M x w * U w y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single w]
  · intro z _ hz
    rw [h z hz, zero_mul]
  · intro hw
    exact absurd (Finset.mem_univ w) hw

private lemma row_diag {n : ℕ} (q : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ) (h01 : g 0 1 = 0)
    (h10 : g 1 0 = 0) (U : Op n) (x y : Bits n) :
    (onQubit q g * U) x y = g (x q) (x q) * U x y := by
  rw [row_single _ _ x x y]
  · simp [onQubit]
  · intro z hzx
    simp only [onQubit, Matrix.of_apply]
    split_ifs with h
    · have hq : x q ≠ z q := by
        intro hq
        apply hzx
        funext j
        by_cases hj : j = q
        · subst hj
          exact hq.symm
        · exact (h j hj).symm
      rcases fin2_cases (x q) with ha | ha <;> rcases fin2_cases (z q) with hb | hb <;>
        simp_all
    · rfl

private def flipIf {n : ℕ} (c t : Fin n) (x : Bits n) : Bits n :=
  if x c = 1 then Function.update x t (1 - x t) else x

private lemma row_cnot {n : ℕ} (c t : Fin n) (hct : c ≠ t) (U : Op n) (x y : Bits n) :
    (controlled c t matX * U) x y = U (flipIf c t x) y := by
  rw [row_single _ _ x (flipIf c t x) y]
  · rcases fin2_cases (x c) with hc | hc
    · simp [controlled, flipIf, hct, hc]
    · have hne : ∀ j, j ≠ t → x j = Function.update x t (1 - x t) j := by
        intro j hj
        simp [hj]
      have hf : flipIf c t x = Function.update x t (1 - x t) := by
        simp [flipIf, hc]
      have hc0 : ¬ (x c = 0) := by
        rw [hc]
        decide
      have hent : controlled c t matX x (Function.update x t (1 - x t)) = 1 := by
        simp only [controlled, Matrix.of_apply]
        rw [if_neg hct, if_neg hc0, if_pos hne, Function.update_self]
        rcases fin2_cases (x t) with ht | ht <;> rw [ht] <;> first | rfl | simp [matX]
      rw [hf, hent, one_mul]
  · intro z hz
    rcases fin2_cases (x c) with hc | hc
    · have hz' : z ≠ x := by simpa [flipIf, hc] using hz
      simp [controlled, hct, hc, Ne.symm hz']
    · simp only [flipIf, hc, if_true] at hz
      simp only [controlled, Matrix.of_apply, if_neg hct, hc]
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false]
      split_ifs with h
      · have hzt : z t = x t := by
          rcases fin2_cases (x t) with ht | ht <;> rcases fin2_cases (z t) with hz' | hz' <;>
            simp_all <;>
          · exfalso
            apply hz
            funext j
            by_cases hj : j = t
            · subst hj
              simp [hz', ht]
            · simp [Function.update_apply, hj, h j hj]
        rw [hzt]
        rcases fin2_cases (x t) with ht | ht <;> simp [ht, matX]
      · rfl

private lemma row_T {n : ℕ} (q : Fin n) (U : Op n) (x y : Bits n) :
    ((Gate.T q).mat * U) x y = (if x q = 1 then omega else 1) * U x y := by
  show (onQubit q matT * U) x y = _
  rw [row_diag q matT (by simp [matT]) (by simp [matT])]
  rcases fin2_cases (x q) with h | h <;> simp [h, matT]

private lemma row_Tdg {n : ℕ} (q : Fin n) (U : Op n) (x y : Bits n) :
    ((Gate.Tdg q).mat * U) x y = (if x q = 1 then star omega else 1) * U x y := by
  show (onQubit q matTdg * U) x y = _
  rw [row_diag q matTdg (by simp [matTdg]) (by simp [matTdg])]
  rcases fin2_cases (x q) with h | h <;> simp [h, matTdg]

private lemma row_CNOT {n : ℕ} (c t : Fin n) (hct : c ≠ t) (U : Op n) (x y : Bits n) :
    ((Gate.CNOT c t).mat * U) x y = U (flipIf c t x) y :=
  row_cnot c t hct U x y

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

private lemma bits3_eq (x : Bits 3) : x = ![x 0, x 1, x 2] := by
  funext i
  fin_cases i <;> rfl
private lemma row_H {n : ℕ} (q : Fin n) (U : Op n) (x y : Bits n) :
    ((Gate.H q).mat * U) x y =
      matH (x q) 0 * U (Function.update x q 0) y + matH (x q) 1 * U (Function.update x q 1) y := by
  show (onQubit q matH * U) x y = _
  have hne : ∀ (b : Fin 2) (j : Fin n), j ≠ q → x j = Function.update x q b j := by
    intro b j hj
    simp [hj]
  have h01 : Function.update x q 0 ≠ Function.update x q 1 := by
    intro h
    have := congrFun h q
    simp at this
  rw [Matrix.mul_apply, Fintype.sum_eq_add (Function.update x q 0) (Function.update x q 1) h01]
  · simp only [onQubit, Matrix.of_apply]
    rw [if_pos (hne 0), if_pos (hne 1), Function.update_self, Function.update_self]
  · intro z hz
    simp only [onQubit, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h
    have hzq : ∀ b : Fin 2, z q = b → z = Function.update x q b := by
      intro b hb
      funext j
      by_cases hj : j = q
      · subst hj
        simp [hb]
      · simp [hj, h j hj]
    rcases fin2_cases (z q) with hb | hb
    · exact hz.1 (hzq 0 hb)
    · exact hz.2 (hzq 1 hb)


private lemma row_S {n : ℕ} (q : Fin n) (U : Op n) (x y : Bits n) :
    ((Gate.S q).mat * U) x y = (if x q = 1 then Complex.I else 1) * U x y := by
  show (onQubit q matS * U) x y = _
  rw [row_diag q matS (by simp [matS]) (by simp [matS])]
  rcases fin2_cases (x q) with h | h <;> simp [h, matS]

private lemma row_Sdg {n : ℕ} (q : Fin n) (U : Op n) (x y : Bits n) :
    ((Gate.Sdg q).mat * U) x y = (if x q = 1 then -Complex.I else 1) * U x y := by
  show (onQubit q matSdg * U) x y = _
  rw [row_diag q matSdg (by simp [matSdg]) (by simp [matSdg])]
  rcases fin2_cases (x q) with h | h <;> simp [h, matSdg]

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

private def C : Circuit 3 :=
  [Gate.S 2, Gate.H 2, Gate.T 2, Gate.CNOT 1 2, Gate.Tdg 2, Gate.CNOT 0 2, Gate.T 2,
    Gate.CNOT 1 2, Gate.Tdg 2, Gate.H 2, Gate.Sdg 2]

private lemma C_tCount : Circuit.tCount C ≤ 4 := by
  decide

private lemma C_mat : Circuit.mat C = Matrix.diagonal (fun x : Bits 3 =>
    if x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 1 then (-1 : ℂ) else 1) * toffoli := by
  ext x y
  simp only [Circuit.mat, C, List.foldl_cons, List.foldl_nil]
  simp only [row_T, row_Tdg, row_CNOT, row_H, row_S, row_Sdg, ne_eq, Fin.reduceEq,
    not_false_eq_true, Matrix.one_apply, toffoli, Matrix.diagonal_mul, Matrix.of_apply]
  rw [bits3_eq x, bits3_eq y]
  generalize x 0 = a, x 1 = b, x 2 = c, y 0 = d, y 1 = e, y 2 = f
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    simp (config := { decide := true }) [flipIf, star_omega, matH, I_eq] <;>
    (try ring_nf) <;>
    (try simp only [w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, isq]) <;> (try ring_nf) <;> (try simp only [w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, isq]) <;>
    (try ring_nf) <;> first | done | (norm_num; done)

end PEqualBQP.Outside.L_deq_33.B

namespace PEqualBQP.Outside.L_deq_33.E

open PEqualBQP

def mapGate {m n : ℕ} (f : Fin m → Fin n) : Gate m → Gate n
  | .H q => .H (f q)
  | .S q => .S (f q)
  | .Sdg q => .Sdg (f q)
  | .T q => .T (f q)
  | .Tdg q => .Tdg (f q)
  | .X q => .X (f q)
  | .Z q => .Z (f q)
  | .CNOT c t => .CNOT (f c) (f t)
  | .CZ c t => .CZ (f c) (f t)

noncomputable def emb {m n : ℕ} (f : Fin m → Fin n) (M : Op m) : Op n :=
  Matrix.of fun x y =>
    if (∀ j, (∀ i, f i ≠ j) → x j = y j) then M (fun i => x (f i)) (fun i => y (f i)) else 0

lemma eq_iff_agree {m n : ℕ} (f : Fin m → Fin n) (x y : Bits n) :
    x = y ↔ ((∀ j, (∀ i, f i ≠ j) → x j = y j) ∧ (fun i => x (f i)) = (fun i => y (f i))) := by
  constructor
  · rintro rfl; exact ⟨fun _ _ => rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext j
    by_cases hr : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hr
      exact congrFun h2 i
    · exact h1 j (fun i e => hr ⟨i, e⟩)

lemma key_iff {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f) (q : Fin m) (x y : Bits n) :
    (∀ j, j ≠ f q → x j = y j) ↔
      ((∀ j, (∀ i, f i ≠ j) → x j = y j) ∧ ∀ i, i ≠ q → x (f i) = y (f i)) := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (fun e => hj q e.symm), fun i hi => h (f i) (fun e => hi (hf e))⟩
  · rintro ⟨h1, h2⟩ j hj
    by_cases hr : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hr
      exact h2 i (fun e => hj (e ▸ rfl))
    · exact h1 j (fun i e => hr ⟨i, e⟩)

lemma emb_one {m n : ℕ} (f : Fin m → Fin n) : emb f (1 : Op m) = 1 := by
  ext x y
  simp only [emb, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · rw [if_pos h, if_pos ((eq_iff_agree f x y).1 h).1, if_pos ((eq_iff_agree f x y).1 h).2]
  · rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd ((eq_iff_agree f x y).2 ⟨h1, h2⟩) h
    · rfl
    · rfl

lemma emb_onQubit {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f) (q : Fin m)
    (g : Matrix (Fin 2) (Fin 2) ℂ) : emb f (onQubit q g) = onQubit (f q) g := by
  ext x y
  simp only [emb, onQubit, Matrix.of_apply]
  by_cases h : ∀ j, j ≠ f q → x j = y j
  · obtain ⟨h1, h2⟩ := (key_iff hf q x y).1 h
    rw [if_pos h, if_pos h1, if_pos h2]
  · rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd ((key_iff hf q x y).2 ⟨h1, h2⟩) h
    · rfl
    · rfl

lemma emb_controlled {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f) (c t : Fin m)
    (g : Matrix (Fin 2) (Fin 2) ℂ) : emb f (controlled c t g) = controlled (f c) (f t) g := by
  ext x y
  simp only [emb, controlled, Matrix.of_apply, hf.eq_iff]
  have E := eq_iff_agree f x y
  have K := key_iff hf t x y
  by_cases hct : c = t
  · simp only [if_pos hct]
    by_cases h : x = y
    · rw [if_pos h, if_pos (E.1 h).1, if_pos (E.1 h).2]
    · rw [if_neg h]
      split_ifs with h1 h2
      · exact absurd (E.2 ⟨h1, h2⟩) h
      · rfl
      · rfl
  · simp only [if_neg hct]
    by_cases hc : x (f c) = 0
    · simp only [if_pos hc]
      by_cases h : x = y
      · rw [if_pos h, if_pos (E.1 h).1, if_pos (E.1 h).2]
      · rw [if_neg h]
        split_ifs with h1 h2
        · exact absurd (E.2 ⟨h1, h2⟩) h
        · rfl
        · rfl
    · simp only [if_neg hc]
      by_cases h : ∀ j, j ≠ f t → x j = y j
      · obtain ⟨h1, h2⟩ := K.1 h
        rw [if_pos h, if_pos h1, if_pos h2]
      · rw [if_neg h]
        split_ifs with h1 h2
        · exact absurd (K.2 ⟨h1, h2⟩) h
        · rfl
        · rfl

noncomputable def merge {m n : ℕ} (f : Fin m → Fin n) (y : Bits n) (w : Bits m) : Bits n :=
  fun j => if h : ∃ i, f i = j then w h.choose else y j

lemma merge_f {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f) (y : Bits n) (w : Bits m)
    (i : Fin m) : merge f y w (f i) = w i := by
  have h : ∃ i', f i' = f i := ⟨i, rfl⟩
  simp only [merge, dif_pos h]
  rw [hf h.choose_spec]

lemma merge_off {m n : ℕ} (f : Fin m → Fin n) (y : Bits n) (w : Bits m)
    (j : Fin n) (hj : ∀ i, f i ≠ j) : merge f y w j = y j := by
  have h : ¬ ∃ i, f i = j := fun ⟨i, e⟩ => hj i e
  simp only [merge, dif_neg h]

lemma emb_mul {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f) (A B : Op m) :
    emb f (A * B) = emb f A * emb f B := by
  ext x y
  simp only [Matrix.mul_apply]
  by_cases hxy : ∀ j, (∀ i, f i ≠ j) → x j = y j
  · simp only [emb, Matrix.of_apply, if_pos hxy, Matrix.mul_apply]
    symm
    refine (Fintype.sum_of_injective (merge f y) ?_ _ _ ?_ ?_).symm
    · intro w w' e
      funext i
      have := congrFun e (f i)
      rwa [merge_f hf, merge_f hf] at this
    · intro z hz
      have hz' : ¬ ∀ j, (∀ i, f i ≠ j) → z j = y j := by
        intro hzy
        apply hz
        refine ⟨fun i => z (f i), ?_⟩
        funext j
        by_cases hr : ∃ i, f i = j
        · obtain ⟨i, rfl⟩ := hr
          rw [merge_f hf]
        · rw [merge_off f y _ j (fun i e => hr ⟨i, e⟩), hzy j (fun i e => hr ⟨i, e⟩)]
      rw [if_neg hz', mul_zero]
    · intro w
      have h1 : ∀ j, (∀ i, f i ≠ j) → x j = merge f y w j := by
        intro j hj; rw [merge_off f y w j hj]; exact hxy j hj
      have h2 : ∀ j, (∀ i, f i ≠ j) → merge f y w j = y j := by
        intro j hj; rw [merge_off f y w j hj]
      rw [if_pos h1, if_pos h2]
      simp only [merge_f hf]
  · simp only [emb, Matrix.of_apply, if_neg hxy]
    symm
    apply Finset.sum_eq_zero
    intro z _
    by_cases h1 : ∀ j, (∀ i, f i ≠ j) → x j = z j
    · by_cases h2 : ∀ j, (∀ i, f i ≠ j) → z j = y j
      · exact absurd (fun j hj => (h1 j hj).trans (h2 j hj)) hxy
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma emb_gate {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f) (g : Gate m) :
    emb f g.mat = (mapGate f g).mat := by
  cases g <;> simp only [Gate.mat, mapGate, emb_onQubit hf, emb_controlled hf]

lemma foldl_mat {n : ℕ} (C : Circuit n) (U : Op n) :
    C.foldl (fun U g => g.mat * U) U = Circuit.mat C * U := by
  induction C generalizing U with
  | nil => simp [Circuit.mat]
  | cons g C ih =>
    simp only [List.foldl_cons, Circuit.mat]
    rw [ih, ih (g.mat * 1), mul_one, Matrix.mul_assoc]

lemma mat_append {n : ℕ} (A B : Circuit n) : Circuit.mat (A ++ B) = Circuit.mat B * Circuit.mat A := by
  conv_lhs => rw [Circuit.mat, List.foldl_append]
  rw [foldl_mat B]
  rfl

lemma emb_mat {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f) (C : Circuit m) :
    emb f (Circuit.mat C) = Circuit.mat (C.map (mapGate f)) := by
  induction C with
  | nil => simp [Circuit.mat, emb_one]
  | cons g C ih =>
    have h1 : Circuit.mat (g :: C) = Circuit.mat C * g.mat := by
      rw [show g :: C = [g] ++ C from rfl, mat_append]; simp [Circuit.mat]
    have h2 : Circuit.mat ((g :: C).map (mapGate f)) =
        Circuit.mat (C.map (mapGate f)) * (mapGate f g).mat := by
      rw [List.map_cons, show mapGate f g :: C.map (mapGate f) = [mapGate f g] ++ C.map (mapGate f)
        from rfl, mat_append]; simp [Circuit.mat]
    rw [h1, h2, emb_mul hf, ih, emb_gate hf]

lemma tCount_map {m n : ℕ} (f : Fin m → Fin n) (C : Circuit m) :
    Circuit.tCount (C.map (mapGate f)) = Circuit.tCount C := by
  simp only [Circuit.tCount, List.countP_map]
  congr 1
  funext g
  cases g <;> rfl

end PEqualBQP.Outside.L_deq_33.E

namespace PEqualBQP.Outside.L_deq_33

open PEqualBQP PEqualBQP.Outside.L_deq_33.E

noncomputable def RM : Op 3 :=
  Matrix.diagonal (fun x : Bits 3 => if x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 1 then (-1 : ℂ) else 1) * toffoli

lemma RM_col0 (u v : Bits 3) (hv : v 2 = 0) :
    RM u v = if u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = (if v 0 = 1 ∧ v 1 = 1 then 1 else 0) then 1 else 0 := by
  revert hv
  rw [A.bits3_eq u, A.bits3_eq v]
  generalize u 0 = a, u 1 = b, u 2 = c, v 0 = d, v 1 = e, v 2 = f
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    simp (config := { decide := true }) [RM, toffoli, Matrix.diagonal_mul, Function.update_apply]

lemma RM_colA (u v : Bits 3) (hv : v 2 = if v 0 = 1 ∧ v 1 = 1 then 1 else 0) :
    RM u v = if u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = 0 then 1 else 0 := by
  revert hv
  rw [A.bits3_eq u, A.bits3_eq v]
  generalize u 0 = a, u 1 = b, u 2 = c, v 0 = d, v 1 = e, v 2 = f
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    simp (config := { decide := true }) [RM, toffoli, Matrix.diagonal_mul, Function.update_apply]

end PEqualBQP.Outside.L_deq_33

namespace PEqualBQP.Outside.L_deq_33

open PEqualBQP PEqualBQP.Outside.L_deq_33.E

lemma ite_and_helper {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (h : P ∧ Q ↔ R)
    (a : ℂ) : (if P then (if Q then a else 0) else 0) = if R then a else 0 := by
  have h' : R ↔ P ∧ Q := h.symm
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ, h']

lemma RTOF_ex : ∃ C : Circuit 3, Circuit.tCount C ≤ 4 ∧ Circuit.mat C = RM :=
  ⟨B.C, B.C_tCount, B.C_mat⟩

theorem step (n : ℕ) (hn : 2 ≤ n)
    (ih : ∃ C : Circuit (2 * n - 1), Circuit.tCount C ≤ 8 * n - 9 ∧ ∀ (x y : Bits (2 * n - 1)),
      (∀ j : Fin (2 * n - 1), n + 1 ≤ j.val → y j = 0) →
      Circuit.mat C x y = if x = y then
        (if ∀ j : Fin (2 * n - 1), j.val < n + 1 → y j = 1 then (-1 : ℂ) else 1) else 0) :
    ∃ C : Circuit (2 * (n + 1) - 1), Circuit.tCount C ≤ 8 * (n + 1) - 9 ∧
      ∀ (x y : Bits (2 * (n + 1) - 1)),
      (∀ j : Fin (2 * (n + 1) - 1), n + 1 + 1 ≤ j.val → y j = 0) →
      Circuit.mat C x y = if x = y then
        (if ∀ j : Fin (2 * (n + 1) - 1), j.val < n + 1 + 1 → y j = 1 then (-1 : ℂ) else 1)
        else 0 := by
  obtain ⟨Cn, hT, hM⟩ := ih
  obtain ⟨R, hRT, hRM⟩ := RTOF_ex
  let g : Fin 3 → Fin (2 * (n + 1) - 1) :=
    fun i => ⟨if i.val = 2 then 2 * n else i.val, by split_ifs <;> omega⟩
  let f : Fin (2 * n - 1) → Fin (2 * (n + 1) - 1) :=
    fun i => ⟨if i.val = 0 then 2 * n else i.val + 1, by split_ifs <;> omega⟩
  have hgv : ∀ i, (g i).val = if i.val = 2 then 2 * n else i.val := fun i => rfl
  have hfv : ∀ i, (f i).val = if i.val = 0 then 2 * n else i.val + 1 := fun i => rfl
  have hg : Function.Injective g := by
    intro a b e
    have e' := congrArg Fin.val e
    rw [hgv, hgv] at e'
    apply Fin.ext
    have := a.isLt; have := b.isLt
    split_ifs at e' <;> omega
  have hf : Function.Injective f := by
    intro a b e
    have e' := congrArg Fin.val e
    rw [hfv, hfv] at e'
    apply Fin.ext
    have := a.isLt; have := b.isLt
    split_ifs at e' <;> omega
  refine ⟨R.map (mapGate g) ++ Cn.map (mapGate f) ++ R.map (mapGate g), ?_, ?_⟩
  · have h1 : Circuit.tCount (R.map (mapGate g) ++ Cn.map (mapGate f) ++ R.map (mapGate g)) =
        Circuit.tCount (R.map (mapGate g)) + Circuit.tCount (Cn.map (mapGate f)) +
          Circuit.tCount (R.map (mapGate g)) := by
      simp only [Circuit.tCount, List.countP_append]
    rw [h1, tCount_map, tCount_map]
    omega
  intro x y hy
  rw [mat_append, mat_append, ← emb_mat hg, ← emb_mat hf, hRM]
  have g01 : g 0 ≠ g 1 := hg.ne (by decide)
  have g02 : g 0 ≠ g 2 := hg.ne (by decide)
  have g12 : g 1 ≠ g 2 := hg.ne (by decide)
  have hg2 : (g 2).val = 2 * n := rfl
  have hy2 : y (g 2) = 0 := hy (g 2) (by rw [hg2]; omega)
  set y' : Bits (2 * (n + 1) - 1) :=
    Function.update y (g 2) (if y (g 0) = 1 ∧ y (g 1) = 1 then 1 else 0) with hy'
  have y'0 : y' (g 0) = y (g 0) := by rw [hy', Function.update_of_ne g02]
  have y'1 : y' (g 1) = y (g 1) := by rw [hy', Function.update_of_ne g12]
  have y'2 : y' (g 2) = if y (g 0) = 1 ∧ y (g 1) = 1 then 1 else 0 := by
    rw [hy', Function.update_self]
  have offg : ∀ j, j ≠ g 0 → j ≠ g 1 → j ≠ g 2 → ∀ i, g i ≠ j := by
    intro j h0 h1 h2 i
    fin_cases i
    · exact fun e => h0 e.symm
    · exact fun e => h1 e.symm
    · exact fun e => h2 e.symm
  -- step A
  have stepA : ∀ z, emb g RM z y = if z = y' then 1 else 0 := by
    intro z
    simp only [emb, Matrix.of_apply]
    rw [RM_col0 _ _ hy2]
    have key : ((∀ j, (∀ i, g i ≠ j) → z j = y j) ∧ (z (g 0) = y (g 0) ∧ z (g 1) = y (g 1) ∧
        z (g 2) = if y (g 0) = 1 ∧ y (g 1) = 1 then 1 else 0)) ↔ z = y' := by
      constructor
      · rintro ⟨h1, ha, hb, hc⟩
        funext j
        by_cases j0 : j = g 0
        · rw [j0, y'0]; exact ha
        by_cases j1 : j = g 1
        · rw [j1, y'1]; exact hb
        by_cases j2 : j = g 2
        · rw [j2, y'2]; exact hc
        rw [hy', Function.update_of_ne j2]
        exact h1 j (offg j j0 j1 j2)
      · rintro rfl
        refine ⟨fun j hj => ?_, y'0, y'1, y'2⟩
        rw [hy', Function.update_of_ne (fun e => hj 2 e.symm)]
    exact ite_and_helper key 1
  -- step C
  have stepC : ∀ z, emb g RM z y' = if z = y then 1 else 0 := by
    intro z
    simp only [emb, Matrix.of_apply]
    rw [RM_colA _ _ (by simp only [y'0, y'1, y'2])]
    have key : ((∀ j, (∀ i, g i ≠ j) → z j = y' j) ∧ (z (g 0) = y' (g 0) ∧ z (g 1) = y' (g 1) ∧
        z (g 2) = 0)) ↔ z = y := by
      constructor
      · rintro ⟨h1, ha, hb, hc⟩
        funext j
        by_cases j0 : j = g 0
        · rw [j0, ← y'0]; exact ha
        by_cases j1 : j = g 1
        · rw [j1, ← y'1]; exact hb
        by_cases j2 : j = g 2
        · rw [j2, hy2]; exact hc
        rw [h1 j (offg j j0 j1 j2), hy', Function.update_of_ne j2]
      · rintro rfl
        refine ⟨fun j hj => ?_, y'0.symm, y'1.symm, hy2⟩
        rw [hy', Function.update_of_ne (fun e => hj 2 e.symm)]
    exact ite_and_helper key 1
  -- step B
  have fne : ∀ j : Fin (2 * n - 1), j.val ≠ 0 → f j ≠ g 2 := by
    intro j hj e
    have e' := congrArg Fin.val e
    rw [hfv, hg2, if_neg hj] at e'
    have := j.isLt
    omega
  have hanc : ∀ j : Fin (2 * n - 1), n + 1 ≤ j.val → y' (f j) = 0 := by
    intro j hj
    rw [hy', Function.update_of_ne (fne j (by omega))]
    apply hy
    rw [hfv, if_neg (by omega)]
    omega
  have hph : (∀ j : Fin (2 * n - 1), j.val < n + 1 → y' (f j) = 1) ↔
      ∀ j : Fin (2 * (n + 1) - 1), j.val < n + 1 + 1 → y j = 1 := by
    have e0 : g 0 = ⟨0, by omega⟩ := Fin.ext rfl
    have e1 : g 1 = ⟨1, by omega⟩ := Fin.ext rfl
    constructor
    · intro h j hj
      by_cases hj01 : j.val ≤ 1
      · have h0 := h ⟨0, by omega⟩ (by simp)
        have hf0 : f ⟨0, by omega⟩ = g 2 := Fin.ext (by rw [hfv, hg2]; rfl)
        rw [hf0, y'2] at h0
        have hc : y (g 0) = 1 ∧ y (g 1) = 1 := by
          by_contra hc
          rw [if_neg hc] at h0
          exact absurd h0 (by decide)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj01 with h' | h'
        · have : j = g 0 := by rw [e0]; exact Fin.ext h'
          rw [this]; exact hc.1
        · have : j = g 1 := by rw [e1]; exact Fin.ext h'
          rw [this]; exact hc.2
      · have hk := h ⟨j.val - 1, by omega⟩ (by simp; omega)
        have hfj : f ⟨j.val - 1, by omega⟩ = j := Fin.ext (by rw [hfv]; simp only [Fin.val_mk]; rw [if_neg (by omega)]; omega)
        rw [hy', Function.update_of_ne (fne _ (by simp; omega)), hfj] at hk
        exact hk
    · intro h j hj
      by_cases j0 : j.val = 0
      · have hf0 : f j = g 2 := Fin.ext (by rw [hfv, hg2, if_pos j0])
        rw [hf0, y'2, if_pos]
        refine ⟨h _ (by rw [hgv]; simp), h _ (by rw [hgv]; simp)⟩
      · rw [hy', Function.update_of_ne (fne j j0)]
        apply h
        rw [hfv, if_neg j0]
        omega
  have stepB : ∀ w, emb f (Circuit.mat Cn) w y' = if w = y' then
      (if ∀ j : Fin (2 * (n + 1) - 1), j.val < n + 1 + 1 → y j = 1 then (-1 : ℂ) else 1) else 0 := by
    intro w
    simp only [emb, Matrix.of_apply]
    rw [hM _ _ hanc]
    have E := eq_iff_agree f w y'
    simp only [hph]
    exact ite_and_helper E.symm _
  simp only [Matrix.mul_apply, stepA, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, stepB, stepC]
  split_ifs <;> simp

end PEqualBQP.Outside.L_deq_33

theorem PEqualBQP.Outside.L_deq_33 : ∀ n : ℕ, 2 ≤ n → ∃ C : PEqualBQP.Circuit (2 * n - 1), PEqualBQP.Circuit.tCount C ≤ 8 * n - 9 ∧ ∀ (x y : PEqualBQP.Bits (2 * n - 1)), (∀ j : Fin (2 * n - 1), n + 1 ≤ j.val → y j = 0) → PEqualBQP.Circuit.mat C x y = if x = y then (if ∀ j : Fin (2 * n - 1), j.val < n + 1 → y j = 1 then (-1 : ℂ) else 1) else 0 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨PEqualBQP.Outside.L_deq_33.A.C, PEqualBQP.Outside.L_deq_33.A.C_tCount, ?_⟩
    intro x y _
    show PEqualBQP.Circuit.mat (n := 3) PEqualBQP.Outside.L_deq_33.A.C x y =
      if x = y then (if ∀ j : Fin 3, j.val < 3 → y j = 1 then (-1 : ℂ) else 1) else 0
    rw [PEqualBQP.Outside.L_deq_33.A.C_mat]
    simp only [PEqualBQP.ccz, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, if_pos rfl]
      refine if_congr ⟨fun h j _ => by rw [h], fun h => funext fun j => h j j.isLt⟩ rfl rfl
    · rw [if_neg hxy, if_neg hxy]
  | succ n hn ih => exact PEqualBQP.Outside.L_deq_33.step n hn ih
