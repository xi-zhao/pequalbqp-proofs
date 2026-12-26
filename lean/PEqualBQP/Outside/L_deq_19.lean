import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_deq_19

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

private lemma row_cs (U : Op 2) (x y : Bits 2) :
    (controlled (0 : Fin 2) (1 : Fin 2) matS * U) x y =
      (if x 0 = 1 ∧ x 1 = 1 then Complex.I else 1) * U x y := by
  rw [row_single _ _ x x y]
  · rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
      simp [controlled, matS, h0, h1]
  · intro z hzx
    simp only [controlled, Matrix.of_apply]
    have hne01 : (0 : Fin 2) ≠ 1 := by decide
    rw [if_neg hne01]
    rcases fin2_cases (x 0) with h0 | h0
    · simp [h0, Ne.symm hzx]
    · have h0ne : ¬ (x 0 = 0) := by rw [h0]; decide
      rw [if_neg h0ne]
      split_ifs with hall
      · have h1ne : x 1 ≠ z 1 := by
          intro h1eq
          apply hzx
          funext j
          fin_cases j
          · exact (hall 0 (by decide)).symm
          · exact h1eq.symm
        rcases fin2_cases (x 1) with ha | ha <;> rcases fin2_cases (z 1) with hb | hb <;>
          simp_all [matS]
      · rfl

private lemma sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma omega_sq : omega ^ 2 = Complex.I := by
  rw [omega, div_pow, sqrt2_sq, add_sq, Complex.I_sq]
  ring

private lemma omega_mul_star : omega * star omega = 1 := by
  rw [omega, Complex.star_def, map_div₀, Complex.conj_ofReal, map_add, map_one, Complex.conj_I]
  rw [div_mul_div_comm, ← sq, sqrt2_sq]
  ring_nf
  rw [Complex.I_sq]
  norm_num

private lemma star_mul_omega : star omega * omega = 1 := by
  rw [mul_comm]
  exact omega_mul_star

private lemma bits2_eq (x : Bits 2) : x = ![x 0, x 1] := by
  funext i
  fin_cases i <;> rfl

private lemma foldl_mul (l : Circuit 2) (U : Op 2) :
    l.foldl (fun U g => g.mat * U) U = Circuit.mat l * U := by
  induction l generalizing U with
  | nil => simp [Circuit.mat]
  | cons g l ih =>
    simp only [Circuit.mat, List.foldl_cons] at ih ⊢
    rw [ih, ih (g.mat * 1), mul_one, mul_assoc]

private def C_cs : Circuit 2 :=
  [Gate.T 0, Gate.T 1, Gate.CNOT 0 1, Gate.Tdg 1, Gate.CNOT 0 1]

private lemma C_cs_mat : Circuit.mat C_cs = controlled (0 : Fin 2) (1 : Fin 2) matS := by
  ext x y
  simp only [Circuit.mat, C_cs, List.foldl_cons, List.foldl_nil]
  simp only [row_T, row_Tdg, row_CNOT, ne_eq, Fin.reduceEq, not_false_eq_true,
    Matrix.one_apply, controlled, Matrix.of_apply, ↓reduceIte]
  rw [bits2_eq x, bits2_eq y]
  generalize x 0 = a, x 1 = b, y 0 = c, y 1 = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp (config := { decide := true }) [matS] <;>
    first
    | exact star_mul_omega
    | (rw [← sq]; exact omega_sq)

private def C_qft : Circuit 2 :=
  [Gate.H 0] ++ C_cs ++ [Gate.H 1, Gate.CNOT 0 1, Gate.CNOT 1 0, Gate.CNOT 0 1]

private lemma C_qft_tCount : Circuit.tCount C_qft ≤ 3 := by
  decide

private lemma C_qft_decomp :
    Circuit.mat C_qft =
      (Gate.CNOT 0 1).mat * ((Gate.CNOT 1 0).mat * ((Gate.CNOT 0 1).mat *
        ((Gate.H 1).mat * (controlled (0 : Fin 2) (1 : Fin 2) matS * ((Gate.H 0).mat * 1))))) := by
  simp only [Circuit.mat, C_qft, List.cons_append, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  rw [foldl_mul, C_cs_mat]

private lemma I_pow_four : Complex.I ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
  norm_num

private lemma I_pow_six : Complex.I ^ 6 = -1 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, I_pow_four, Complex.I_sq, one_mul]

private lemma I_pow_nine : Complex.I ^ 9 = Complex.I := by
  rw [show (9 : ℕ) = 4 * 2 + 1 from rfl, pow_add, pow_mul, I_pow_four, one_pow, one_mul, pow_one]

private lemma C_qft_mat :
    Circuit.mat C_qft =
      Matrix.of (fun x y : Bits 2 =>
        (1 / 2 : ℂ) * Complex.I ^ ((2 * (x 0 : ℕ) + (x 1 : ℕ)) * (2 * (y 0 : ℕ) + (y 1 : ℕ)))) := by
  rw [C_qft_decomp]
  ext x y
  simp only [row_CNOT, row_H, row_cs, ne_eq, Fin.reduceEq, not_false_eq_true,
    Matrix.one_apply, Matrix.of_apply]
  rw [bits2_eq x, bits2_eq y]
  generalize x 0 = a, x 1 = b, y 0 = c, y 1 = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp (config := { decide := true }) [flipIf, matH, div_eq_mul_inv,
      I_pow_six, I_pow_nine, Complex.I_sq] <;>
    ring_nf <;>
    simp [inv_pow, sqrt2_sq] <;>
    ring

theorem main_proof :
    ∃ C : PEqualBQP.Circuit 2,
      PEqualBQP.Circuit.mat C =
        Matrix.of (fun x y : PEqualBQP.Bits 2 =>
          (1 / 2 : ℂ) * Complex.I ^ ((2 * (x 0 : ℕ) + (x 1 : ℕ)) * (2 * (y 0 : ℕ) + (y 1 : ℕ)))) ∧
      PEqualBQP.Circuit.tCount C ≤ 3 :=
  ⟨C_qft, C_qft_mat, C_qft_tCount⟩

end PEqualBQP.Outside.L_deq_19

theorem PEqualBQP.Outside.L_deq_19 :
    ∃ C : PEqualBQP.Circuit 2,
      PEqualBQP.Circuit.mat C =
        Matrix.of (fun x y : PEqualBQP.Bits 2 =>
          (1 / 2 : ℂ) * Complex.I ^ ((2 * (x 0 : ℕ) + (x 1 : ℕ)) * (2 * (y 0 : ℕ) + (y 1 : ℕ)))) ∧
      PEqualBQP.Circuit.tCount C ≤ 3 :=
  PEqualBQP.Outside.L_deq_19.main_proof
