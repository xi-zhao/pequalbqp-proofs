import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_deq_20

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

private def C_ccz : Circuit 3 :=
  [Gate.T 0, Gate.T 1, Gate.T 2, Gate.CNOT 0 1, Gate.Tdg 1, Gate.CNOT 1 2, Gate.T 2,
    Gate.CNOT 0 2, Gate.Tdg 2, Gate.CNOT 0 1, Gate.CNOT 1 2, Gate.CNOT 0 2, Gate.Tdg 2,
    Gate.CNOT 0 2]

private lemma C_ccz_mat : Circuit.mat C_ccz = ccz := by
  ext x y
  simp only [Circuit.mat, C_ccz, List.foldl_cons, List.foldl_nil]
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

private lemma foldl_mul (l : Circuit 3) (U : Op 3) :
    l.foldl (fun U g => g.mat * U) U = Circuit.mat l * U := by
  induction l generalizing U with
  | nil => simp [Circuit.mat]
  | cons g l ih =>
    simp only [Circuit.mat, List.foldl_cons] at ih ⊢
    rw [ih, ih (g.mat * 1), mul_one, mul_assoc]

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

private lemma row_ccz (U : Op 3) (x y : Bits 3) :
    (ccz * U) x y = (if x = (fun _ => 1) then -1 else 1) * U x y := by
  simp [ccz, Matrix.diagonal_mul]

private def C_tof : Circuit 3 := Gate.H 2 :: C_ccz ++ [Gate.H 2]

private lemma C_tof_conj : Circuit.mat C_tof = (Gate.H 2).mat * (ccz * ((Gate.H 2).mat * 1)) := by
  simp only [Circuit.mat, C_tof, List.cons_append, List.foldl_cons, List.foldl_append,
    List.foldl_nil]
  rw [foldl_mul, C_ccz_mat]

private lemma C_tof_mat : Circuit.mat C_tof = toffoli := by
  rw [C_tof_conj]
  ext x y
  simp only [row_H, row_ccz, Matrix.one_apply, toffoli, Matrix.of_apply]
  rw [bits3_eq x, bits3_eq y]
  generalize x 0 = a, x 1 = b, x 2 = c, y 0 = d, y 1 = e, y 2 = f
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    simp (config := { decide := true }) [Function.update_apply, matH] <;>
    ring_nf <;>
    simp [inv_pow, sqrt2_sq]

private def tofPerm (x : Bits 3) : Bits 3 :=
  if x 0 = 1 ∧ x 1 = 1 then Function.update x 2 (1 - x 2) else x

private lemma row_toffoli (U : Op 3) (x y : Bits 3) :
    (toffoli * U) x y = U (tofPerm x) y := by
  rw [row_single _ _ x (tofPerm x) y]
  · simp only [toffoli, tofPerm, Matrix.of_apply]
    split_ifs <;> simp_all
  · intro z hz
    simp only [toffoli, tofPerm, Matrix.of_apply] at hz ⊢
    split_ifs at hz ⊢ <;> simp_all

private def fredkin : Op 3 :=
  Matrix.of (fun x y : Bits 3 =>
    if x 0 = 1 then (if y = Function.update (Function.update x 1 (x 2)) 2 (x 1) then (1 : ℂ) else 0)
    else (if y = x then 1 else 0))

private lemma fredkin_perm (x : Bits 3) :
    flipIf (2 : Fin 3) 1 (tofPerm (flipIf (2 : Fin 3) 1 x)) =
      if x 0 = 1 then Function.update (Function.update x 1 (x 2)) 2 (x 1) else x := by
  rw [bits3_eq x]
  generalize x 0 = a, x 1 = b, x 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    (funext i; fin_cases i <;> decide)

private lemma cnot21_toffoli_cnot21 :
    (Gate.CNOT (2 : Fin 3) 1).mat * (toffoli * ((Gate.CNOT (2 : Fin 3) 1).mat * 1)) = fredkin := by
  ext x y
  rw [row_CNOT 2 1 (by decide), row_toffoli, row_CNOT 2 1 (by decide)]
  simp only [Matrix.one_apply, fredkin, Matrix.of_apply, fredkin_perm]
  by_cases h0 : x 0 = 1
  · simp only [h0, ite_true]
    exact if_congr eq_comm rfl rfl
  · simp only [h0, ite_false]
    exact if_congr eq_comm rfl rfl

private def C_fred : Circuit 3 := [Gate.CNOT 2 1] ++ C_tof ++ [Gate.CNOT 2 1]

private lemma C_fred_tCount : Circuit.tCount C_fred ≤ 7 := by
  decide

private lemma C_fred_mat : Circuit.mat C_fred = fredkin := by
  simp only [Circuit.mat, C_fred, List.cons_append, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  rw [foldl_mul, C_tof_mat]
  exact cnot21_toffoli_cnot21

theorem main_proof :
    ∃ C : PEqualBQP.Circuit 3,
      PEqualBQP.Circuit.mat C =
        Matrix.of (fun x y : PEqualBQP.Bits 3 =>
          if x 0 = 1 then (if y = Function.update (Function.update x 1 (x 2)) 2 (x 1) then (1 : ℂ) else 0)
          else (if y = x then 1 else 0)) ∧
      PEqualBQP.Circuit.tCount C ≤ 7 :=
  ⟨C_fred, C_fred_mat, C_fred_tCount⟩

end PEqualBQP.Outside.L_deq_20

theorem PEqualBQP.Outside.L_deq_20 :
    ∃ C : PEqualBQP.Circuit 3,
      PEqualBQP.Circuit.mat C =
        Matrix.of (fun x y : PEqualBQP.Bits 3 =>
          if x 0 = 1 then (if y = Function.update (Function.update x 1 (x 2)) 2 (x 1) then (1 : ℂ) else 0)
          else (if y = x then 1 else 0)) ∧
      PEqualBQP.Circuit.tCount C ≤ 7 :=
  PEqualBQP.Outside.L_deq_20.main_proof
