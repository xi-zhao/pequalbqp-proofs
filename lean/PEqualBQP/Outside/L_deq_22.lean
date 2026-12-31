import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_deq_22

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


private lemma w32 : omega ^ 32 = 1 := by
  rw [show 32 = 0 + 4 * 8 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w33 : omega ^ 33 = omega := by
  rw [show 33 = 1 + 4 * 8 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w34 : omega ^ 34 = omega ^ 2 := by
  rw [show 34 = 2 + 4 * 8 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w35 : omega ^ 35 = omega ^ 3 := by
  rw [show 35 = 3 + 4 * 8 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w36 : omega ^ 36 = -(1) := by
  rw [show 36 = 0 + 4 * 9 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w37 : omega ^ 37 = -(omega) := by
  rw [show 37 = 1 + 4 * 9 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w38 : omega ^ 38 = -(omega ^ 2) := by
  rw [show 38 = 2 + 4 * 9 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w39 : omega ^ 39 = -(omega ^ 3) := by
  rw [show 39 = 3 + 4 * 9 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w40 : omega ^ 40 = 1 := by
  rw [show 40 = 0 + 4 * 10 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w41 : omega ^ 41 = omega := by
  rw [show 41 = 1 + 4 * 10 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w42 : omega ^ 42 = omega ^ 2 := by
  rw [show 42 = 2 + 4 * 10 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w43 : omega ^ 43 = omega ^ 3 := by
  rw [show 43 = 3 + 4 * 10 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w44 : omega ^ 44 = -(1) := by
  rw [show 44 = 0 + 4 * 11 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w45 : omega ^ 45 = -(omega) := by
  rw [show 45 = 1 + 4 * 11 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w46 : omega ^ 46 = -(omega ^ 2) := by
  rw [show 46 = 2 + 4 * 11 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma w47 : omega ^ 47 = -(omega ^ 3) := by
  rw [show 47 = 3 + 4 * 11 from rfl, pow_add, pow_mul, omega_four]; norm_num

private lemma isq4 : ((Real.sqrt 2 : ℂ))⁻¹ ^ 4 = 1 / 4 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, isq]; norm_num

private lemma bits5_eq (x : Bits 5) : x = ![x 0, x 1, x 2, x 3, x 4] := by
  funext i
  fin_cases i <;> rfl

private lemma foldl_mul {n : ℕ} (l : Circuit n) (U : Op n) :
    l.foldl (fun U g => g.mat * U) U = Circuit.mat l * U := by
  induction l generalizing U with
  | nil => simp [Circuit.mat]
  | cons g l ih =>
    simp only [Circuit.mat, List.foldl_cons] at ih ⊢
    rw [ih, ih (g.mat * 1), mul_one, mul_assoc]

private def R5 : Circuit 5 :=
  [Gate.H 4, Gate.T 4, Gate.CNOT 1 4, Gate.Tdg 4, Gate.CNOT 0 4, Gate.T 4, Gate.CNOT 1 4,
    Gate.Tdg 4, Gate.H 4]

private def D5 : Circuit 5 :=
  [Gate.T 2, Gate.T 3, Gate.T 4, Gate.CNOT 2 3, Gate.Tdg 3, Gate.CNOT 3 4, Gate.T 4,
    Gate.CNOT 2 4, Gate.Tdg 4, Gate.CNOT 2 3, Gate.CNOT 3 4, Gate.CNOT 2 4, Gate.Tdg 4,
    Gate.CNOT 2 4]

private def ph5 (x : Bits 5) : ℂ := if x 2 = 1 ∧ x 3 = 1 ∧ x 4 = 1 then -1 else 1

private lemma D5_mat : Circuit.mat D5 = Matrix.diagonal ph5 := by
  ext x y
  simp only [Circuit.mat, D5, List.foldl_cons, List.foldl_nil]
  simp only [row_T, row_Tdg, row_CNOT, ne_eq, Fin.reduceEq, not_false_eq_true,
    Matrix.one_apply, ph5, Matrix.diagonal_apply]
  rw [bits5_eq x, bits5_eq y]
  generalize x 0 = a, x 1 = b, x 2 = c, x 3 = d, x 4 = e, y 0 = a', y 1 = b', y 2 = c',
    y 3 = d', y 4 = e'
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;> fin_cases d' <;> fin_cases e' <;>
    simp (config := { decide := true }) [flipIf, star_omega] <;>
    (try ring_nf) <;>
    (try simp only [w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, isq]) <;>
    (try ring_nf) <;> first | done | (norm_num; done)

private def C : Circuit 5 := R5 ++ D5 ++ R5

private lemma C_tCount : Circuit.tCount C ≤ 15 := by
  decide

private lemma C_split : Circuit.mat C =
    R5.foldl (fun U g => g.mat * U) (Matrix.diagonal ph5 * R5.foldl (fun U g => g.mat * U) 1) := by
  rw [Circuit.mat, C, List.foldl_append, List.foldl_append, foldl_mul D5, D5_mat]

set_option maxHeartbeats 4000000 in
private lemma C_entry_00 (x y : Bits 5) (hy : y 4 = 0) (hA : x 0 = 0) (hB : x 1 = 0) :
    Circuit.mat C x y =
    if x = y then (if y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1 ∧ y 3 = 1 then (-1 : ℂ) else 1) else 0 := by
  rw [C_split]
  simp only [R5, List.foldl_cons, List.foldl_nil]
  simp only [row_T, row_Tdg, row_CNOT, row_H, ne_eq, Fin.reduceEq, not_false_eq_true,
    Matrix.one_apply, Matrix.diagonal_mul, ph5]
  rw [bits5_eq x, bits5_eq y]
  rw [bits5_eq y] at hy
  rw [hA, hB]
  generalize x 2 = c, x 3 = d, x 4 = e, y 0 = a', y 1 = b', y 2 = c',
    y 3 = d', y 4 = e' at hy ⊢
  subst hy
  fin_cases c <;> fin_cases d <;> fin_cases e <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;> fin_cases d' <;>
    simp (config := { decide := true }) [flipIf, star_omega, matH] <;>
    (try ring_nf) <;>
    (try simp only [w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, isq, isq4]) <;>
    (try ring_nf) <;> (try simp only [w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, isq, isq4]) <;>
    (try ring_nf) <;> first | done | (norm_num; done)

set_option maxHeartbeats 4000000 in
private lemma C_entry_01 (x y : Bits 5) (hy : y 4 = 0) (hA : x 0 = 0) (hB : x 1 = 1) :
    Circuit.mat C x y =
    if x = y then (if y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1 ∧ y 3 = 1 then (-1 : ℂ) else 1) else 0 := by
  rw [C_split]
  simp only [R5, List.foldl_cons, List.foldl_nil]
  simp only [row_T, row_Tdg, row_CNOT, row_H, ne_eq, Fin.reduceEq, not_false_eq_true,
    Matrix.one_apply, Matrix.diagonal_mul, ph5]
  rw [bits5_eq x, bits5_eq y]
  rw [bits5_eq y] at hy
  rw [hA, hB]
  generalize x 2 = c, x 3 = d, x 4 = e, y 0 = a', y 1 = b', y 2 = c',
    y 3 = d', y 4 = e' at hy ⊢
  subst hy
  fin_cases c <;> fin_cases d <;> fin_cases e <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;> fin_cases d' <;>
    simp (config := { decide := true }) [flipIf, star_omega, matH] <;>
    (try ring_nf) <;>
    (try simp only [w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, isq, isq4]) <;>
    (try ring_nf) <;> (try simp only [w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, isq, isq4]) <;>
    (try ring_nf) <;> first | done | (norm_num; done)

set_option maxHeartbeats 4000000 in
private lemma C_entry_10 (x y : Bits 5) (hy : y 4 = 0) (hA : x 0 = 1) (hB : x 1 = 0) :
    Circuit.mat C x y =
    if x = y then (if y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1 ∧ y 3 = 1 then (-1 : ℂ) else 1) else 0 := by
  rw [C_split]
  simp only [R5, List.foldl_cons, List.foldl_nil]
  simp only [row_T, row_Tdg, row_CNOT, row_H, ne_eq, Fin.reduceEq, not_false_eq_true,
    Matrix.one_apply, Matrix.diagonal_mul, ph5]
  rw [bits5_eq x, bits5_eq y]
  rw [bits5_eq y] at hy
  rw [hA, hB]
  generalize x 2 = c, x 3 = d, x 4 = e, y 0 = a', y 1 = b', y 2 = c',
    y 3 = d', y 4 = e' at hy ⊢
  subst hy
  fin_cases c <;> fin_cases d <;> fin_cases e <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;> fin_cases d' <;>
    simp (config := { decide := true }) [flipIf, star_omega, matH] <;>
    (try ring_nf) <;>
    (try simp only [w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, isq, isq4]) <;>
    (try ring_nf) <;> (try simp only [w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, isq, isq4]) <;>
    (try ring_nf) <;> first | done | (norm_num; done)

set_option maxHeartbeats 4000000 in
private lemma C_entry_11 (x y : Bits 5) (hy : y 4 = 0) (hA : x 0 = 1) (hB : x 1 = 1) :
    Circuit.mat C x y =
    if x = y then (if y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1 ∧ y 3 = 1 then (-1 : ℂ) else 1) else 0 := by
  rw [C_split]
  simp only [R5, List.foldl_cons, List.foldl_nil]
  simp only [row_T, row_Tdg, row_CNOT, row_H, ne_eq, Fin.reduceEq, not_false_eq_true,
    Matrix.one_apply, Matrix.diagonal_mul, ph5]
  rw [bits5_eq x, bits5_eq y]
  rw [bits5_eq y] at hy
  rw [hA, hB]
  generalize x 2 = c, x 3 = d, x 4 = e, y 0 = a', y 1 = b', y 2 = c',
    y 3 = d', y 4 = e' at hy ⊢
  subst hy
  fin_cases c <;> fin_cases d <;> fin_cases e <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;> fin_cases d' <;>
    simp (config := { decide := true }) [flipIf, star_omega, matH] <;>
    (try ring_nf) <;>
    (try simp only [w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, isq, isq4]) <;>
    (try ring_nf) <;> (try simp only [w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, isq, isq4]) <;>
    (try ring_nf) <;> first | done | (norm_num; done)

private lemma C_entry (x y : Bits 5) (hy : y 4 = 0) : Circuit.mat C x y =
    if x = y then (if y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1 ∧ y 3 = 1 then (-1 : ℂ) else 1) else 0 := by
  rcases fin2_cases (x 0) with hA | hA <;> rcases fin2_cases (x 1) with hB | hB
  · exact C_entry_00 x y hy hA hB
  · exact C_entry_01 x y hy hA hB
  · exact C_entry_10 x y hy hA hB
  · exact C_entry_11 x y hy hA hB

end PEqualBQP.Outside.L_deq_22

theorem PEqualBQP.Outside.L_deq_22 : ∃ C : PEqualBQP.Circuit 5, PEqualBQP.Circuit.tCount C ≤ 15 ∧ ∀ (x y : PEqualBQP.Bits 5), y (4 : Fin 5) = 0 → PEqualBQP.Circuit.mat C x y = if x = y then (if y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1 ∧ y 3 = 1 then (-1 : ℂ) else 1) else 0 :=
  ⟨PEqualBQP.Outside.L_deq_22.C, PEqualBQP.Outside.L_deq_22.C_tCount,
    PEqualBQP.Outside.L_deq_22.C_entry⟩
