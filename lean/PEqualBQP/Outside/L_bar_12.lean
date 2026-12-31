import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_bar_12.B7

open PEqualBQP

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma sqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h; have hs := sqrt2_sq; rw [h] at hs; norm_num at hs

private def signBit (b : Fin 2) : ℂ := if b = 0 then 1 else -1

private lemma signBit_add (u v : Fin 2) : signBit (u + v) = signBit u * signBit v := by
  fin_cases u <;> fin_cases v <;> simp [signBit]

private lemma signBit_zero : signBit 0 = 1 := rfl
private lemma signBit_one : signBit 1 = -1 := by simp [signBit]

private lemma fin2_one_add_one : (1 : Fin 2) + 1 = 0 := rfl

private lemma matH_00 : matH 0 0 = 1 / (Real.sqrt 2 : ℂ) := rfl
private lemma matH_01 : matH 0 1 = 1 / (Real.sqrt 2 : ℂ) := rfl
private lemma matH_10 : matH 1 0 = 1 / (Real.sqrt 2 : ℂ) := rfl
private lemma matH_11 : matH 1 1 = -1 / (Real.sqrt 2 : ℂ) := rfl

private lemma matT_00 : matT 0 0 = 1 := rfl
private lemma matT_01 : matT 0 1 = 0 := rfl
private lemma matT_10 : matT 1 0 = 0 := rfl
private lemma matT_11 : matT 1 1 = omega := rfl

private lemma matTdg_00 : matTdg 0 0 = 1 := rfl
private lemma matTdg_01 : matTdg 0 1 = 0 := rfl
private lemma matTdg_10 : matTdg 1 0 = 0 := rfl
private lemma matTdg_11 : matTdg 1 1 = star omega := rfl

private lemma matX_00 : matX 0 0 = 0 := rfl
private lemma matX_01 : matX 0 1 = 1 := rfl
private lemma matX_10 : matX 1 0 = 1 := rfl
private lemma matX_11 : matX 1 1 = 0 := rfl

private lemma star_omega : star omega = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
  simp [omega, Complex.conj_ofReal]; ring

private lemma fin2_add_self (a : Fin 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma bits_add_self {n : ℕ} (a : Bits n) : a + a = 0 := by
  funext j; exact fin2_add_self (a j)

private lemma eq_add_iff {n : ℕ} (x y a : Bits n) : y = x + a ↔ x = y + a := by
  constructor
  · intro h; rw [h, add_assoc, bits_add_self, add_zero]
  · intro h; rw [h, add_assoc, bits_add_self, add_zero]

private def bitDot {n : ℕ} (a b : Bits n) : Fin 2 := ∑ q, a q * b q

private lemma bitDot_add_left {n : ℕ} (a₁ a₂ b : Bits n) :
    bitDot (a₁ + a₂) b = bitDot a₁ b + bitDot a₂ b := by
  unfold bitDot
  rw [← Finset.sum_add_distrib]
  congr 1; funext q; simp [add_mul]

private lemma bitDot_add_right {n : ℕ} (a b₁ b₂ : Bits n) :
    bitDot a (b₁ + b₂) = bitDot a b₁ + bitDot a b₂ := by
  unfold bitDot
  rw [← Finset.sum_add_distrib]
  congr 1; funext q; simp [mul_add]

private lemma bitDot_zero_left {n : ℕ} (b : Bits n) : bitDot 0 b = 0 := by
  simp [bitDot]

private def eBit {n : ℕ} (q : Fin n) : Bits n := fun j => if j = q then 1 else 0

private lemma bitDot_eBit_left {n : ℕ} (q : Fin n) (x : Bits n) :
    bitDot (eBit q) x = x q := by
  unfold bitDot eBit
  rw [Finset.sum_eq_single q]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ q) h

private def pauliOp {n : ℕ} (a b : Bits n) : Op n :=
  Matrix.of fun x y => if y = x + a then signBit (bitDot b x) else 0

private def IsScaledPauli {n : ℕ} (M : Op n) : Prop :=
  ∃ (c : ℂ) (a b : Bits n), M = c • pauliOp a b

private lemma pauliOp_mul {n : ℕ} (a₁ b₁ a₂ b₂ : Bits n) :
    pauliOp a₁ b₁ * pauliOp a₂ b₂ =
      signBit (bitDot b₂ a₁) • pauliOp (a₁ + a₂) (b₁ + b₂) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [pauliOp, Matrix.of_apply]
  rw [Finset.sum_eq_single (x + a₁)]
  · simp only [ite_true]
    rw [show x + a₁ + a₂ = x + (a₁ + a₂) by abel]
    by_cases h : y = x + (a₁ + a₂)
    · rw [if_pos h, if_pos h, bitDot_add_right, bitDot_add_left, signBit_add, signBit_add]
      ring
    · rw [if_neg h, if_neg h, mul_zero, mul_zero]
  · intro z _ hz
    rw [if_neg hz, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_bits_eq_update {n : ℕ} (q : Fin n) (x : Bits n)
    (f : Bits n → ℂ)
    (hf : ∀ z, (¬ ∀ j, j ≠ q → z j = x j) → f z = 0) :
    ∑ z : Bits n, f z =
      f (Function.update x q 0) + f (Function.update x q 1) := by
  have hne : Function.update x q 0 ≠ Function.update x q 1 := by
    intro h; have hq := congrFun h q; simp at hq
  rw [← Finset.sum_subset (Finset.subset_univ
    ({Function.update x q 0, Function.update x q 1} : Finset (Bits n)))]
  · rw [Finset.sum_pair hne]
  · intro z _ hz
    apply hf; intro hall; apply hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases fin2_cases (z q) with h | h
    · left; funext j; by_cases hj : j = q
      · subst hj; simpa using h
      · rw [Function.update_of_ne hj]; exact hall j hj
    · right; funext j; by_cases hj : j = q
      · subst hj; simpa using h
      · rw [Function.update_of_ne hj]; exact hall j hj

private lemma onQubit_mul {n : ℕ} (q : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit q A * onQubit q B = onQubit q (A * B) := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases hxy : ∀ j, j ≠ q → x j = y j
  · rw [sum_bits_eq_update q x]
    · have h0x : ∀ j, j ≠ q → x j = Function.update x q 0 j :=
        fun j hj => (Function.update_of_ne hj _ _).symm
      have h1x : ∀ j, j ≠ q → x j = Function.update x q 1 j :=
        fun j hj => (Function.update_of_ne hj _ _).symm
      have h0y : ∀ j, j ≠ q → Function.update x q 0 j = y j := by
        intro j hj; rw [Function.update_of_ne hj]; exact hxy j hj
      have h1y : ∀ j, j ≠ q → Function.update x q 1 j = y j := by
        intro j hj; rw [Function.update_of_ne hj]; exact hxy j hj
      simp only [onQubit, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Function.update_self]
      rw [if_pos hxy, if_pos h0x, if_pos h1x, if_pos h0y, if_pos h1y]
    · intro z hz
      have : ¬ ∀ j, j ≠ q → x j = z j := fun h => hz fun j hj => (h j hj).symm
      simp only [onQubit, Matrix.of_apply]; rw [if_neg this, zero_mul]
  · simp only [onQubit, Matrix.of_apply]; rw [if_neg hxy]
    apply Finset.sum_eq_zero; intro z _
    by_cases hxz : ∀ j, j ≠ q → x j = z j
    · have hzy : ¬ ∀ j, j ≠ q → z j = y j :=
        fun h => hxy fun j hj => (hxz j hj).trans (h j hj)
      rw [if_neg hzy, mul_zero]
    · rw [if_neg hxz, zero_mul]

private lemma onQubit_conjTranspose {n : ℕ} (q : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.conjTranspose (onQubit q A) = onQubit q (Matrix.conjTranspose A) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, onQubit, Matrix.of_apply]
  by_cases h : ∀ j, j ≠ q → x j = y j
  · have h' : ∀ j, j ≠ q → y j = x j := fun j hj => (h j hj).symm
    rw [if_pos h', if_pos h]
  · have h' : ¬ ∀ j, j ≠ q → y j = x j := fun hy => h (fun j hj => (hy j hj).symm)
    rw [if_neg h', if_neg h]; simp

private lemma gate_X_eq_pauli {n : ℕ} (q : Fin n) :
    (Gate.X q).mat = pauliOp (eBit q) 0 := by
  ext x y
  simp only [Gate.mat, onQubit, pauliOp, Matrix.of_apply, bitDot_zero_left, signBit_zero]
  by_cases hxy : ∀ j, j ≠ q → x j = y j
  · rw [if_pos hxy]
    rcases fin2_cases (x q) with hx | hx <;> rcases fin2_cases (y q) with hy | hy
    · have hne : y ≠ x + eBit q := by
        intro h; have := congrFun h q; simp [eBit, hx, hy] at this
      rw [if_neg hne]; simp [matX, hx, hy]
    · have heq : y = x + eBit q := by
        funext j; by_cases hj : j = q
        · subst hj; simp [eBit, hx, hy]
        · simp [eBit, hj, (hxy j hj).symm]
      rw [if_pos heq]; simp [matX, hx, hy]
    · have heq : y = x + eBit q := by
        funext j; by_cases hj : j = q
        · subst hj; simp [eBit, hx, hy]
        · simp [eBit, hj, (hxy j hj).symm]
      rw [if_pos heq]; simp [matX, hx, hy]
    · have hne : y ≠ x + eBit q := by
        intro h; have := congrFun h q; simp [eBit, hx, hy] at this
      rw [if_neg hne]; simp [matX, hx, hy]
  · rw [if_neg hxy]
    have hne : y ≠ x + eBit q := by
      intro h; apply hxy; intro j hj
      have := congrFun h j; simp [eBit, hj] at this; exact this.symm
    rw [if_neg hne]

private lemma gate_Z_eq_pauli {n : ℕ} (q : Fin n) :
    (Gate.Z q).mat = pauliOp 0 (eBit q) := by
  ext x y
  simp only [Gate.mat, onQubit, pauliOp, Matrix.of_apply, add_zero, bitDot_eBit_left]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos (fun _ _ => rfl), if_pos rfl]
    rcases fin2_cases (x q) with h | h <;> simp [matZ, signBit, h]
  · rw [if_neg (Ne.symm hxy)]
    by_cases hall : ∀ j, j ≠ q → x j = y j
    · rw [if_pos hall]
      have hqne : x q ≠ y q := by
        intro hq; apply hxy; funext j; by_cases hj : j = q
        · subst hj; exact hq
        · exact hall j hj
      rcases fin2_cases (x q) with hx | hx <;> rcases fin2_cases (y q) with hy | hy
      · exact absurd (hx.trans hy.symm) hqne
      · simp [matZ, hx, hy]
      · simp [matZ, hx, hy]
      · exact absurd (hx.trans hy.symm) hqne
    · rw [if_neg hall]

private lemma diag_conj_pauli {n : ℕ} (d : Bits n → ℂ) (a b : Bits n) :
    Matrix.diagonal d * pauliOp a b * Matrix.conjTranspose (Matrix.diagonal d) =
      Matrix.of fun x y =>
        if y = x + a then d x * star (d (x + a)) * signBit (bitDot b x) else 0 := by
  ext x y
  have h1 : Matrix.diagonal d * pauliOp a b =
      Matrix.of fun u v => d u * pauliOp a b u v := by
    ext u v; rw [Matrix.diagonal_mul]; rfl
  have h2 : Matrix.conjTranspose (Matrix.diagonal d) = Matrix.diagonal (fun u => star (d u)) := by
    ext u v; simp [Matrix.conjTranspose_apply, Matrix.diagonal]
    by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [h1, h2, Matrix.mul_diagonal]
  simp only [pauliOp, Matrix.of_apply]
  by_cases h : y = x + a
  · subst h; simp only [ite_true]; ring
  · simp [h]

private lemma onQubit_diag {n : ℕ} (q : Fin n) (u v : ℂ) :
    onQubit q !![u, 0; 0, v] = Matrix.diagonal (fun x : Bits n => if x q = 0 then u else v) := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.diagonal]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos (fun _ _ => rfl), if_pos rfl]
    rcases fin2_cases (x q) with h | h <;> simp [h]
  · rw [if_neg hxy]
    by_cases hall : ∀ j, j ≠ q → x j = y j
    · rw [if_pos hall]
      have hqne : x q ≠ y q := by
        intro hq; apply hxy; funext j; by_cases hj : j = q
        · subst hj; exact hq
        · exact hall j hj
      rcases fin2_cases (x q) with hx | hx <;> rcases fin2_cases (y q) with hy | hy
      · exact absurd (hx.trans hy.symm) hqne
      · simp [hx, hy]
      · simp [hx, hy]
      · exact absurd (hx.trans hy.symm) hqne
    · rw [if_neg hall]

private lemma conj_S {n : ℕ} (q : Fin n) (a b : Bits n) :
    IsScaledPauli ((Gate.S q).mat * pauliOp a b * Matrix.conjTranspose (Gate.S q).mat) := by
  have hS : (Gate.S q).mat = Matrix.diagonal (fun x : Bits n => if x q = 0 then 1 else Complex.I) :=
    onQubit_diag q 1 Complex.I
  rw [hS, diag_conj_pauli]
  rcases fin2_cases (a q) with ha0 | ha1
  · refine ⟨1, a, b, ?_⟩
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, one_mul, pauliOp]
    by_cases h : y = x + a
    · rw [if_pos h, if_pos h]
      have hx : (x + a) q = x q := by simp [ha0]
      rw [hx]
      rcases fin2_cases (x q) with hq | hq <;> simp [hq]
    · rw [if_neg h, if_neg h]
  · refine ⟨-Complex.I, a, b + eBit q, ?_⟩
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, pauliOp]
    by_cases h : y = x + a
    · rw [if_pos h, if_pos h, bitDot_add_left, bitDot_eBit_left, signBit_add]
      rcases fin2_cases (x q) with hq | hq
      · have hxa : (x + a) q = 1 := by simp [hq, ha1]
        simp [hq, hxa, signBit]
      · have hxa : (x + a) q = 0 := by simp [hq, ha1]
        by_cases hbx : bitDot b x = 0 <;> simp [hq, hxa, signBit, hbx]
    · rw [if_neg h, if_neg h, mul_zero]

private lemma conj_Sdg {n : ℕ} (q : Fin n) (a b : Bits n) :
    IsScaledPauli ((Gate.Sdg q).mat * pauliOp a b * Matrix.conjTranspose (Gate.Sdg q).mat) := by
  have hS : (Gate.Sdg q).mat = Matrix.diagonal (fun x : Bits n => if x q = 0 then 1 else -Complex.I) :=
    onQubit_diag q 1 (-Complex.I)
  rw [hS, diag_conj_pauli]
  rcases fin2_cases (a q) with ha0 | ha1
  · refine ⟨1, a, b, ?_⟩
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, one_mul, pauliOp]
    by_cases h : y = x + a
    · rw [if_pos h, if_pos h]
      have hx : (x + a) q = x q := by simp [ha0]
      rw [hx]
      rcases fin2_cases (x q) with hq | hq <;> simp [hq]
    · rw [if_neg h, if_neg h]
  · refine ⟨Complex.I, a, b + eBit q, ?_⟩
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, pauliOp]
    by_cases h : y = x + a
    · rw [if_pos h, if_pos h, bitDot_add_left, bitDot_eBit_left, signBit_add]
      rcases fin2_cases (x q) with hq | hq
      · have hxa : (x + a) q = 1 := by simp [hq, ha1]
        simp [hq, hxa, signBit]
      · have hxa : (x + a) q = 0 := by simp [hq, ha1]
        by_cases hbx : bitDot b x = 0 <;> simp [hq, hxa, signBit, hbx]
    · rw [if_neg h, if_neg h, mul_zero]

private lemma conj_CZ {n : ℕ} (c t : Fin n) (a b : Bits n) :
    IsScaledPauli ((Gate.CZ c t).mat * pauliOp a b * Matrix.conjTranspose (Gate.CZ c t).mat) := by
  by_cases hct : c = t
  · subst hct
    have h1 : (Gate.CZ c c).mat = 1 := by ext x y; simp [Gate.mat, controlled, Matrix.one_apply]
    refine ⟨1, a, b, ?_⟩; simp [h1]
  · have hCZ : (Gate.CZ c t).mat = Matrix.diagonal (fun x : Bits n => signBit (x c * x t)) := by
      ext x y
      simp only [Gate.mat, controlled, Matrix.of_apply, Matrix.diagonal, hct, ite_false]
      by_cases hxy : x = y
      · subst hxy
        rw [if_pos rfl]
        rcases fin2_cases (x c) with hc | hc <;> rcases fin2_cases (x t) with ht | ht <;>
          simp [hc, ht, matZ, signBit]
      · rw [if_neg hxy]
        by_cases hxc : x c = 0
        · rw [if_pos hxc, if_neg hxy]
        · rw [if_neg hxc]
          by_cases hall : ∀ j, j ≠ t → x j = y j
          · rw [if_pos hall]
            have htne : x t ≠ y t := by
              intro ht; apply hxy; funext j; by_cases hj : j = t
              · subst hj; exact ht
              · exact hall j hj
            rcases fin2_cases (x t) with hx | hx <;> rcases fin2_cases (y t) with hy | hy
            · exact absurd (hx.trans hy.symm) htne
            · simp [matZ, hx, hy, hxy]
            · simp [matZ, hx, hy, hxy]
            · exact absurd (hx.trans hy.symm) htne
          · rw [if_neg hall]; simp [hxy]
    rw [hCZ, diag_conj_pauli]
    let b' : Bits n := b + (fun j => if j = c then a t else 0) + (fun j => if j = t then a c else 0)
    refine ⟨signBit (a c * a t), a, b', ?_⟩
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, pauliOp]
    by_cases h : y = x + a
    · rw [if_pos h, if_pos h]
      have hstar : star (signBit ((x + a) c * (x + a) t)) = signBit ((x + a) c * (x + a) t) := by
        unfold signBit; split_ifs <;> simp
      rw [hstar, ← signBit_add]
      have hb' : bitDot b' x = bitDot b x + a t * x c + a c * x t := by
        dsimp only [b']
        rw [bitDot_add_left, bitDot_add_left]
        have h1 : bitDot (fun j => if j = c then a t else 0) x = a t * x c := by
          unfold bitDot; rw [Finset.sum_eq_single c]
          · simp
          · intro j _ hj; simp [hj]
          · intro hc; exact absurd (Finset.mem_univ c) hc
        have h2 : bitDot (fun j => if j = t then a c else 0) x = a c * x t := by
          unfold bitDot; rw [Finset.sum_eq_single t]
          · simp
          · intro j _ hj; simp [hj]
          · intro ht; exact absurd (Finset.mem_univ t) ht
        rw [h1, h2]
      rw [hb', signBit_add, signBit_add, ← signBit_add, ← signBit_add]
      have hexp :
          x c * x t + (x + a) c * (x + a) t = a c * a t + a t * x c + a c * x t := by
        simp only [Pi.add_apply]
        rcases fin2_cases (x c) with xc | xc <;> rcases fin2_cases (x t) with xt | xt <;>
          rcases fin2_cases (a c) with ac | ac <;> rcases fin2_cases (a t) with at' | at' <;>
          simp [xc, xt, ac, at'] <;> decide
      rw [hexp]; simp only [signBit_add]; ring
    · rw [if_neg h, if_neg h, mul_zero]

private def cnotLin {n : ℕ} (c t : Fin n) (x : Bits n) : Bits n :=
  fun j => if j = t then x t + x c else x j

private lemma cnotLin_add {n : ℕ} (c t : Fin n) (x y : Bits n) :
    cnotLin c t (x + y) = cnotLin c t x + cnotLin c t y := by
  funext j; simp only [cnotLin, Pi.add_apply]
  split_ifs <;> abel

private lemma cnotLin_invol {n : ℕ} {c t : Fin n} (hct : c ≠ t) (x : Bits n) :
    cnotLin c t (cnotLin c t x) = x := by
  funext j; simp only [cnotLin]
  by_cases hj : j = t
  · subst hj; simp only [ite_true, if_neg hct]
    rw [add_assoc, fin2_add_self, add_zero]
  · simp [hj]

private lemma conj_CNOT {n : ℕ} (c t : Fin n) (a b : Bits n) :
    IsScaledPauli ((Gate.CNOT c t).mat * pauliOp a b * Matrix.conjTranspose (Gate.CNOT c t).mat) := by
  by_cases hct : c = t
  · subst hct
    have h1 : (Gate.CNOT c c).mat = 1 := by ext x y; simp [Gate.mat, controlled, Matrix.one_apply]
    refine ⟨1, a, b, ?_⟩; simp [h1]
  · have hmat : (Gate.CNOT c t).mat = Matrix.of fun x y : Bits n => if y = cnotLin c t x then 1 else 0 := by
      ext x y
      simp only [Gate.mat, controlled, Matrix.of_apply, hct, ite_false]
      by_cases hxc : x c = 0
      · rw [if_pos hxc]
        have hLx : cnotLin c t x = x := by
          funext j; simp only [cnotLin]
          split_ifs with h
          · subst h; simp [hxc]
          · rfl
        rw [hLx]
        by_cases h : x = y
        · subst h; simp
        · simp [h, Ne.symm h]
      · rw [if_neg hxc]
        have hxc1 : x c = 1 := (fin2_cases (x c)).resolve_left hxc
        by_cases hall : ∀ j, j ≠ t → x j = y j
        · rw [if_pos hall]
          rcases fin2_cases (x t) with hx | hx <;> rcases fin2_cases (y t) with hy | hy
          · have hne : y ≠ cnotLin c t x := by
              intro h; have := congrFun h t; simp [cnotLin, hxc1, hx, hy] at this
            rw [if_neg hne]; simp [matX, hx, hy]
          · have heq : y = cnotLin c t x := by
              funext j; simp only [cnotLin]; by_cases hj : j = t
              · subst hj; simp [hxc1, hx, hy]
              · simp [hj, (hall j hj).symm]
            rw [if_pos heq]; simp [matX, hx, hy]
          · have heq : y = cnotLin c t x := by
              funext j; simp only [cnotLin]; by_cases hj : j = t
              · subst hj; simp [hxc1, hx, hy]
              · simp [hj, (hall j hj).symm]
            rw [if_pos heq]; simp [matX, hx, hy]
          · have hne : y ≠ cnotLin c t x := by
              intro h; have := congrFun h t; simp [cnotLin, hxc1, hx, hy] at this
            rw [if_neg hne]; simp [matX, hx, hy]
        · rw [if_neg hall]
          have hne : y ≠ cnotLin c t x := by
            intro h; apply hall; intro j hj
            have := congrFun h j; simp [cnotLin, hj] at this; exact this.symm
          rw [if_neg hne]
    have hconj : Matrix.conjTranspose (Gate.CNOT c t).mat = (Gate.CNOT c t).mat := by
      rw [hmat]; ext x y; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      have hiff : x = cnotLin c t y ↔ y = cnotLin c t x := by
        constructor
        · intro h; rw [h, cnotLin_invol hct]
        · intro h; rw [h, cnotLin_invol hct]
      by_cases h : y = cnotLin c t x
      · rw [if_pos (hiff.mpr h), if_pos h]; simp
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; simp
    rw [hconj, hmat]
    let b' : Bits n := fun j => if j = c then b c + b t else b j
    refine ⟨1, cnotLin c t a, b', ?_⟩
    ext x y
    rw [Matrix.mul_apply]
    have hstep1 : ∀ z, ((Matrix.of fun u v : Bits n => if v = cnotLin c t u then (1 : ℂ) else 0) * pauliOp a b) x z =
        pauliOp a b (cnotLin c t x) z := by
      intro z; rw [Matrix.mul_apply, Finset.sum_eq_single (cnotLin c t x)]
      · simp
      · intro w _ hw; simp [hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hstep1, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, one_mul]
    rw [Finset.sum_eq_single (cnotLin c t y)]
    · have hiff : cnotLin c t y = cnotLin c t x + a ↔ y = x + cnotLin c t a := by
        constructor
        · intro h
          have := congrArg (cnotLin c t) h
          rw [cnotLin_invol hct, cnotLin_add, cnotLin_invol hct] at this
          exact this
        · intro h
          rw [h, cnotLin_add, cnotLin_invol hct]
      have hdot : bitDot b (cnotLin c t x) = bitDot b' x := by
        unfold bitDot cnotLin
        dsimp only [b']
        have hsplit : ∀ f : Fin n → Fin 2,
            ∑ j : Fin n, f j = f c + f t + ∑ j ∈ (Finset.univ.erase c).erase t, f j := by
          intro f
          have ht : t ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨Ne.symm hct, Finset.mem_univ t⟩
          rw [← Finset.add_sum_erase _ f (Finset.mem_univ c), ← Finset.add_sum_erase _ f ht]
          abel
        rw [hsplit, hsplit]
        have hrest : ∑ j ∈ (Finset.univ.erase c).erase t, b j * (if j = t then x t + x c else x j) =
            ∑ j ∈ (Finset.univ.erase c).erase t, (if j = c then b c + b t else b j) * x j := by
          apply Finset.sum_congr rfl; intro j hj
          have hjt : j ≠ t := (Finset.mem_erase.mp hj).1
          have hjc : j ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [hjt, hjc]
        rw [hrest]
        simp only [hct, Ne.symm hct, ↓reduceIte, mul_add, add_mul]
        abel
      simp only [pauliOp, Matrix.of_apply, cnotLin_invol hct, ite_true, mul_one, hdot]
      by_cases h : y = x + cnotLin c t a
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    · intro z _ hz
      have hne : y ≠ cnotLin c t z := by
        intro h; apply hz; rw [h, cnotLin_invol hct]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma conj_H {n : ℕ} (q : Fin n) (a b : Bits n) :
    IsScaledPauli ((Gate.H q).mat * pauliOp a b * Matrix.conjTranspose (Gate.H q).mat) := by
  have hHconj : Matrix.conjTranspose (Gate.H q).mat = (Gate.H q).mat := by
    simp only [Gate.mat, onQubit_conjTranspose]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [matH, Matrix.conjTranspose_apply]
  rw [hHconj]
  let a' := Function.update a q (b q)
  let b' := Function.update b q (a q)
  refine ⟨signBit (a q * b q), a', b', ?_⟩
  ext x y
  rw [Matrix.mul_apply]
  have hstep1 : ∀ z : Bits n, ((Gate.H q).mat * pauliOp a b) x z =
      if ∀ j, j ≠ q → x j + a j = z j then
        (matH (x q) (z q + a q) * signBit (bitDot b (Function.update x q (z q + a q))))
      else 0 := by
    intro z
    rw [Matrix.mul_apply, sum_bits_eq_update q x]
    · have h0x : ∀ j, j ≠ q → x j = Function.update x q 0 j := fun j hj => (Function.update_of_ne hj _ _).symm
      have h1x : ∀ j, j ≠ q → x j = Function.update x q 1 j := fun j hj => (Function.update_of_ne hj _ _).symm
      simp only [Gate.mat, onQubit, pauliOp, Matrix.of_apply, Function.update_self]
      rw [if_pos h0x, if_pos h1x]
      by_cases hall : ∀ j, j ≠ q → x j + a j = z j
      · rw [if_pos hall]
        rcases fin2_cases (z q + a q) with hza | hza
        · have hz0 : z = Function.update x q 0 + a := by
            funext j; by_cases hj : j = q
            · rw [hj]; simp only [Pi.add_apply, Function.update_self, zero_add]
              rcases fin2_cases (z q) with hz | hz <;> rcases fin2_cases (a q) with ha | ha <;>
                simp [hz, ha] at hza ⊢
            · simp [Function.update_of_ne hj, (hall j hj).symm]
          have hz1 : z ≠ Function.update x q 1 + a := by
            intro h; have := congrFun h q; simp only [Pi.add_apply, Function.update_self] at this
            rcases fin2_cases (z q) with hz | hz <;> rcases fin2_cases (a q) with ha | ha <;>
              simp [hz, ha] at hza this
          rw [if_pos hz0, if_neg hz1, hza]; simp
        · have hz1 : z = Function.update x q 1 + a := by
            funext j; by_cases hj : j = q
            · rw [hj]; simp only [Pi.add_apply, Function.update_self]
              rcases fin2_cases (z q) with hz | hz <;> rcases fin2_cases (a q) with ha | ha <;>
                simp [hz, ha] at hza ⊢
            · simp [Function.update_of_ne hj, (hall j hj).symm]
          have hz0 : z ≠ Function.update x q 0 + a := by
            intro h; have := congrFun h q; simp only [Pi.add_apply, Function.update_self] at this
            rcases fin2_cases (z q) with hz | hz <;> rcases fin2_cases (a q) with ha | ha <;>
              simp [hz, ha] at hza this
          rw [if_neg hz0, if_pos hz1, hza]; simp
      · rw [if_neg hall]
        have hz0 : z ≠ Function.update x q 0 + a := by
          intro h; apply hall; intro j hj; have := congrFun h j; simp [Function.update_of_ne hj] at this; exact this.symm
        have hz1 : z ≠ Function.update x q 1 + a := by
          intro h; apply hall; intro j hj; have := congrFun h j; simp [Function.update_of_ne hj] at this; exact this.symm
        rw [if_neg hz0, if_neg hz1]; simp
    · intro w hw
      have hxw : ¬ ∀ j, j ≠ q → x j = w j := fun h => hw fun j hj => (h j hj).symm
      simp only [Gate.mat, onQubit, Matrix.of_apply]; rw [if_neg hxw, zero_mul]
  simp only [hstep1]
  rw [sum_bits_eq_update q y]
  · have h0y : ∀ j, j ≠ q → Function.update y q 0 j = y j := fun j hj => Function.update_of_ne hj _ _
    have h1y : ∀ j, j ≠ q → Function.update y q 1 j = y j := fun j hj => Function.update_of_ne hj _ _
    simp only [Gate.mat, onQubit, Matrix.of_apply, Function.update_self,
      Matrix.smul_apply, smul_eq_mul, pauliOp]
    rw [if_pos h0y, if_pos h1y]
    by_cases hall : ∀ j, j ≠ q → x j + a j = y j
    · have hall0 : ∀ j, j ≠ q → x j + a j = Function.update y q 0 j := by
        intro j hj; rw [Function.update_of_ne hj]; exact hall j hj
      have hall1 : ∀ j, j ≠ q → x j + a j = Function.update y q 1 j := by
        intro j hj; rw [Function.update_of_ne hj]; exact hall j hj
      rw [if_pos hall0, if_pos hall1]
      have hdot_upd : ∀ (u : Fin 2), bitDot b (Function.update x q u) =
          bitDot b x + b q * x q + b q * u := by
        intro u
        unfold bitDot
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
        have hsum_eq : ∑ j ∈ Finset.univ.erase q, b j * Function.update x q u j =
            ∑ j ∈ Finset.univ.erase q, b j * x j := by
          apply Finset.sum_congr rfl; intro j hj
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [hsum_eq, Function.update_self]
        have hcancel : b q * x q + b q * x q = 0 := fin2_add_self _
        calc b q * u + ∑ j ∈ Finset.univ.erase q, b j * x j
            = (b q * x q + b q * x q) + (b q * u + ∑ j ∈ Finset.univ.erase q, b j * x j) := by
                rw [hcancel, zero_add]
          _ = (b q * x q + ∑ j ∈ Finset.univ.erase q, b j * x j) + b q * x q + b q * u := by abel
      have hdot_b' : bitDot b' x = bitDot b x + b q * x q + a q * x q := by
        unfold bitDot; dsimp only [b']
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
        have hsum_eq : ∑ j ∈ Finset.univ.erase q, Function.update b q (a q) j * x j =
            ∑ j ∈ Finset.univ.erase q, b j * x j := by
          apply Finset.sum_congr rfl; intro j hj
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [hsum_eq, Function.update_self]
        have hcancel : b q * x q + b q * x q = 0 := fin2_add_self _
        calc a q * x q + ∑ j ∈ Finset.univ.erase q, b j * x j
            = (b q * x q + b q * x q) + (a q * x q + ∑ j ∈ Finset.univ.erase q, b j * x j) := by
                rw [hcancel, zero_add]
          _ = (b q * x q + ∑ j ∈ Finset.univ.erase q, b j * x j) + b q * x q + a q * x q := by abel
      rw [hdot_upd, hdot_upd, hdot_b']
      simp only [signBit_add]
      have hyeq : (y = x + a') ↔ y q = x q + b q := by
        constructor
        · intro h; have := congrFun h q; simpa [a'] using this
        · intro h; funext j; by_cases hj : j = q
          · subst hj; simpa [a'] using h
          · simp only [Pi.add_apply, a', Function.update_of_ne hj]; exact (hall j hj).symm
      simp only [hyeq]
      have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := sqrt2_sq
      have hsne : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt2_ne_zero
      have hne01 : (0 : Fin 2) ≠ 1 := by decide
      have hne10 : (1 : Fin 2) ≠ 0 := by decide
      rcases fin2_cases (a q) with ha | ha <;> rcases fin2_cases (b q) with hb | hb <;>
        rcases fin2_cases (x q) with hx | hx <;> rcases fin2_cases (y q) with hy | hy
      all_goals
        simp only [ha, hb, hx, hy, zero_add, add_zero, fin2_one_add_one, mul_zero, zero_mul,
          mul_one, one_mul, signBit_zero, signBit_one, matH_00, matH_01, matH_10, matH_11,
          hne01, hne10, ↓reduceIte]
        field_simp [hsne] <;> ring_nf <;> (try simp only [hs2]) <;> ring
    · have hall0 : ¬ ∀ j, j ≠ q → x j + a j = Function.update y q 0 j := by
        intro h; apply hall; intro j hj; have := h j hj; rwa [Function.update_of_ne hj] at this
      have hall1 : ¬ ∀ j, j ≠ q → x j + a j = Function.update y q 1 j := by
        intro h; apply hall; intro j hj; have := h j hj; rwa [Function.update_of_ne hj] at this
      have hyne : y ≠ x + a' := by
        intro h; apply hall; intro j hj
        have := congrFun h j; simp [a', Function.update_of_ne hj] at this; exact this.symm
      rw [if_neg hall0, if_neg hall1, if_neg hyne]; simp
  · intro z hz
    simp only [Gate.mat, onQubit, Matrix.of_apply]
    rw [if_neg hz, mul_zero]

private lemma conj_clifford_gate {n : ℕ} (g : Gate n) (hg : g.isT = false)
    {M : Op n} (hM : IsScaledPauli M) :
    IsScaledPauli (g.mat * M * Matrix.conjTranspose g.mat) := by
  rcases hM with ⟨c, a, b, rfl⟩
  have hpull : g.mat * (c • pauliOp a b) * Matrix.conjTranspose g.mat =
      c • (g.mat * pauliOp a b * Matrix.conjTranspose g.mat) := by
    simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [hpull]
  suffices h : IsScaledPauli (g.mat * pauliOp a b * Matrix.conjTranspose g.mat) by
    rcases h with ⟨c', a', b', heq⟩
    exact ⟨c * c', a', b', by rw [heq, smul_smul]⟩
  cases g with
  | T q => simp [Gate.isT] at hg
  | Tdg q => simp [Gate.isT] at hg
  | H q => exact conj_H q a b
  | S q => exact conj_S q a b
  | Sdg q => exact conj_Sdg q a b
  | CNOT c t => exact conj_CNOT c t a b
  | CZ c t => exact conj_CZ c t a b
  | X q =>
    have hXc : Matrix.conjTranspose (Gate.X q).mat = (Gate.X q).mat := by
      simp only [Gate.mat, onQubit_conjTranspose]; congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [matX, Matrix.conjTranspose_apply]
    rw [hXc, gate_X_eq_pauli, pauliOp_mul, Matrix.smul_mul, pauliOp_mul, smul_smul]
    exact ⟨_, _, _, rfl⟩
  | Z q =>
    have hZc : Matrix.conjTranspose (Gate.Z q).mat = (Gate.Z q).mat := by
      simp only [Gate.mat, onQubit_conjTranspose]; congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [matZ, Matrix.conjTranspose_apply]
    rw [hZc, gate_Z_eq_pauli, pauliOp_mul, Matrix.smul_mul, pauliOp_mul, smul_smul]
    exact ⟨_, _, _, rfl⟩

private lemma foldl_mul_right {n : ℕ} (C : Circuit n) (M : Op n) :
    C.foldl (fun U g => g.mat * U) M = Circuit.mat C * M := by
  induction C generalizing M with
  | nil => simp [Circuit.mat]
  | cons g C ih =>
    simp only [Circuit.mat, List.foldl_cons, mul_one]
    rw [ih (g.mat * M), ih g.mat, Matrix.mul_assoc]

private lemma circuit_mat_cons {n : ℕ} (g : Gate n) (C : Circuit n) :
    Circuit.mat (g :: C) = Circuit.mat C * g.mat := by
  simpa [Circuit.mat] using foldl_mul_right C g.mat

private lemma conj_clifford_circuit {n : ℕ} (K : Circuit n) (hK : K.IsClifford)
    {M : Op n} (hM : IsScaledPauli M) :
    IsScaledPauli (Circuit.mat K * M * Matrix.conjTranspose (Circuit.mat K)) := by
  induction K generalizing M with
  | nil =>
    simpa [Circuit.mat] using hM
  | cons g K ih =>
    rw [circuit_mat_cons, Matrix.conjTranspose_mul]
    have hassoc : Circuit.mat K * g.mat * M * (Matrix.conjTranspose g.mat * Matrix.conjTranspose (Circuit.mat K)) =
        Circuit.mat K * (g.mat * M * Matrix.conjTranspose g.mat) * Matrix.conjTranspose (Circuit.mat K) := by
      simp [Matrix.mul_assoc]
    rw [hassoc]
    exact ih (fun g' hg' => hK g' (List.mem_cons_of_mem g hg'))
      (conj_clifford_gate g (hK g (List.mem_cons_self ..)) hM)

private lemma onQubit_one {n : ℕ} (q : Fin n) : onQubit q 1 = 1 := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · by_cases hall : ∀ j, j ≠ q → x j = y j
    · have hq : x q ≠ y q := fun heq => h (funext fun j => if hj : j = q then hj ▸ heq else hall j hj)
      simp [h, hq]
    · simp [hall, h]

private lemma onQubit_unitary {n : ℕ} (q : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A * Matrix.conjTranspose A = 1) :
    onQubit q A * Matrix.conjTranspose (onQubit q A) = 1 := by
  rw [onQubit_conjTranspose, onQubit_mul, hA, onQubit_one]

private lemma diag_unitary {n : ℕ} (d : Bits n → ℂ) (hd : ∀ x, d x * star (d x) = 1) :
    Matrix.diagonal d * Matrix.conjTranspose (Matrix.diagonal d) = 1 := by
  have hct : Matrix.conjTranspose (Matrix.diagonal d) = Matrix.diagonal (fun u => star (d u)) := by
    ext u v
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hct, Matrix.diagonal_mul_diagonal]
  ext x y
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp only [ite_true]; exact hd x
  · simp [h]

private lemma matH_conjTranspose : Matrix.conjTranspose matH = matH := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matH, Matrix.conjTranspose_apply]

private lemma inv_sqrt2_mul :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← sq, sqrt2_sq, one_div]

private lemma matH_sq : matH * matH = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matH, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [inv_sqrt2_mul]
    norm_num
  · ring
  · ring
  · have hneg : -1 / (Real.sqrt 2 : ℂ) * (-1 / (Real.sqrt 2 : ℂ)) =
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by ring
    rw [hneg, inv_sqrt2_mul]
    norm_num

private lemma gate_unitary {n : ℕ} (g : Gate n) (hg : g.isT = false) :
    g.mat * Matrix.conjTranspose g.mat = 1 := by
  cases g with
  | T q => simp [Gate.isT] at hg
  | Tdg q => simp [Gate.isT] at hg
  | H q =>
    apply onQubit_unitary
    rw [matH_conjTranspose, matH_sq]
  | S q =>
    apply onQubit_unitary
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matS, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
  | Sdg q =>
    apply onQubit_unitary
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matSdg, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
  | X q =>
    apply onQubit_unitary
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
  | Z q =>
    apply onQubit_unitary
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
  | CZ c t =>
    by_cases hct : c = t
    · subst hct
      have h1 : (Gate.CZ c c).mat = 1 := by ext x y; simp [Gate.mat, controlled, Matrix.one_apply]
      rw [h1]; simp
    · have hCZ : (Gate.CZ c t).mat = Matrix.diagonal (fun x : Bits n => signBit (x c * x t)) := by
        ext x y
        simp only [Gate.mat, controlled, Matrix.of_apply, Matrix.diagonal, hct, ite_false]
        by_cases hxy : x = y
        · subst hxy
          rw [if_pos rfl]
          rcases fin2_cases (x c) with hc | hc <;> rcases fin2_cases (x t) with ht | ht <;>
            simp [hc, ht, matZ, signBit]
        · rw [if_neg hxy]
          by_cases hxc : x c = 0
          · rw [if_pos hxc, if_neg hxy]
          · rw [if_neg hxc]
            by_cases hall : ∀ j, j ≠ t → x j = y j
            · rw [if_pos hall]
              have htne : x t ≠ y t := by
                intro ht; apply hxy; funext j; by_cases hj : j = t
                · subst hj; exact ht
                · exact hall j hj
              rcases fin2_cases (x t) with hx | hx <;> rcases fin2_cases (y t) with hy | hy
              · exact absurd (hx.trans hy.symm) htne
              · simp [matZ, hx, hy, hxy]
              · simp [matZ, hx, hy, hxy]
              · exact absurd (hx.trans hy.symm) htne
            · rw [if_neg hall]; simp [hxy]
      rw [hCZ]
      apply diag_unitary
      intro x
      unfold signBit
      split_ifs <;> simp
  | CNOT c t =>
    by_cases hct : c = t
    · subst hct
      have h1 : (Gate.CNOT c c).mat = 1 := by ext x y; simp [Gate.mat, controlled, Matrix.one_apply]
      rw [h1]; simp
    · have hmat : (Gate.CNOT c t).mat = Matrix.of fun x y : Bits n => if y = cnotLin c t x then 1 else 0 := by
        ext x y
        simp only [Gate.mat, controlled, Matrix.of_apply, hct, ite_false]
        by_cases hxc : x c = 0
        · rw [if_pos hxc]
          have hLx : cnotLin c t x = x := by
            funext j; simp only [cnotLin]
            split_ifs with h
            · subst h; simp [hxc]
            · rfl
          rw [hLx]
          by_cases h : x = y
          · subst h; simp
          · simp [h, Ne.symm h]
        · rw [if_neg hxc]
          have hxc1 : x c = 1 := (fin2_cases (x c)).resolve_left hxc
          by_cases hall : ∀ j, j ≠ t → x j = y j
          · rw [if_pos hall]
            rcases fin2_cases (x t) with hx | hx <;> rcases fin2_cases (y t) with hy | hy
            · have hne : y ≠ cnotLin c t x := by
                intro h; have := congrFun h t; simp [cnotLin, hxc1, hx, hy] at this
              rw [if_neg hne]; simp [matX, hx, hy]
            · have heq : y = cnotLin c t x := by
                funext j; simp only [cnotLin]; by_cases hj : j = t
                · subst hj; simp [hxc1, hx, hy]
                · simp [hj, (hall j hj).symm]
              rw [if_pos heq]; simp [matX, hx, hy]
            · have heq : y = cnotLin c t x := by
                funext j; simp only [cnotLin]; by_cases hj : j = t
                · subst hj; simp [hxc1, hx, hy]
                · simp [hj, (hall j hj).symm]
              rw [if_pos heq]; simp [matX, hx, hy]
            · have hne : y ≠ cnotLin c t x := by
                intro h; have := congrFun h t; simp [cnotLin, hxc1, hx, hy] at this
              rw [if_neg hne]; simp [matX, hx, hy]
          · rw [if_neg hall]
            have hne : y ≠ cnotLin c t x := by
              intro h; apply hall; intro j hj
              have := congrFun h j; simp [cnotLin, hj] at this; exact this.symm
            rw [if_neg hne]
      have hconj : Matrix.conjTranspose (Gate.CNOT c t).mat = (Gate.CNOT c t).mat := by
        rw [hmat]; ext x y; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
        have hiff : x = cnotLin c t y ↔ y = cnotLin c t x := by
          constructor
          · intro h; rw [h, cnotLin_invol hct]
          · intro h; rw [h, cnotLin_invol hct]
        by_cases h : y = cnotLin c t x
        · rw [if_pos (hiff.mpr h), if_pos h]; simp
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; simp
      rw [hconj, hmat]
      ext x y
      rw [Matrix.mul_apply, Finset.sum_eq_single (cnotLin c t x)]
      · simp only [Matrix.of_apply, ite_true, one_mul, Matrix.one_apply, cnotLin_invol hct]
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy, Ne.symm hxy]
      · intro z _ hz
        simp only [Matrix.of_apply, if_neg hz, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h

private lemma clifford_circuit_unitary {n : ℕ} (K : Circuit n) (hK : K.IsClifford) :
    Circuit.mat K * Matrix.conjTranspose (Circuit.mat K) = 1 := by
  induction K with
  | nil => simp [Circuit.mat]
  | cons g K ih =>
    rw [circuit_mat_cons, Matrix.conjTranspose_mul]
    have hg : g.mat * Matrix.conjTranspose g.mat = 1 :=
      gate_unitary g (hK g (List.mem_cons_self ..))
    have hK' : Circuit.mat K * Matrix.conjTranspose (Circuit.mat K) = 1 :=
      ih (fun g' hg' => hK g' (List.mem_cons_of_mem g hg'))
    calc Circuit.mat K * g.mat * (Matrix.conjTranspose g.mat * Matrix.conjTranspose (Circuit.mat K))
        = Circuit.mat K * (g.mat * Matrix.conjTranspose g.mat) * Matrix.conjTranspose (Circuit.mat K) := by
            simp only [Matrix.mul_assoc]
      _ = Circuit.mat K * Matrix.conjTranspose (Circuit.mat K) := by
            rw [hg, mul_one]
      _ = 1 := hK'

private def b00 : Bits 2 := fun _ => 0
private def b10 : Bits 2 := fun q => if q = 0 then 1 else 0
private def b01 : Bits 2 := fun q => if q = 1 then 1 else 0
private def b11 : Bits 2 := fun _ => 1

private lemma cs_eq_diag :
    controlled (0 : Fin 2) (1 : Fin 2) matS =
      Matrix.diagonal (fun x : Bits 2 => if x 0 = 1 ∧ x 1 = 1 then Complex.I else 1) := by
  ext x y
  unfold controlled
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  by_cases hxy : x = y
  · subst hxy
    rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
      simp [h0, h1, h01, matS]
  · by_cases hx0 : x 0 = 0
    · simp [hxy, hx0, h01]
    · by_cases hall : ∀ j : Fin 2, j ≠ 1 → x j = y j
      · have h1ne : x 1 ≠ y 1 := by
          intro h1; apply hxy; funext j; fin_cases j
          · exact hall 0 (by decide)
          · exact h1
        rcases fin2_cases (x 1) with hx | hx <;> rcases fin2_cases (y 1) with hy | hy
        · exact absurd (hx.trans hy.symm) h1ne
        · simp [hxy, hx0, h01, hall, matS, hx, hy]
        · simp [hxy, hx0, h01, hall, matS, hx, hy]
        · exact absurd (hx.trans hy.symm) h1ne
      · simp [hxy, hx0, h01, hall]

private theorem lb7_main :
    ¬ (∃ (C : Circuit 2) (c : ℂ), Circuit.IsClifford C ∧
      Circuit.mat C = c • controlled (0 : Fin 2) (1 : Fin 2) matS) := by
  rintro ⟨C, c, hC, hmat⟩
  have hc_unit : c * star c = 1 := by
    have hunit : Circuit.mat C * Matrix.conjTranspose (Circuit.mat C) = 1 :=
      clifford_circuit_unitary C hC
    rw [hmat, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hunit
    rw [cs_eq_diag, diag_unitary _ (fun x => by split_ifs <;> simp)] at hunit
    have h00 := congrFun (congrFun hunit b00) b00
    simpa [Matrix.smul_apply, Matrix.one_apply] using h00
  have hX : IsScaledPauli (Gate.X (0 : Fin 2)).mat :=
    ⟨1, eBit 0, 0, by rw [one_smul, gate_X_eq_pauli]⟩
  have hconj : IsScaledPauli
      (Circuit.mat C * (Gate.X (0 : Fin 2)).mat * Matrix.conjTranspose (Circuit.mat C)) :=
    conj_clifford_circuit C hC hX
  have hconj_eq :
      Circuit.mat C * (Gate.X (0 : Fin 2)).mat * Matrix.conjTranspose (Circuit.mat C) =
        controlled (0 : Fin 2) (1 : Fin 2) matS * (Gate.X (0 : Fin 2)).mat *
          Matrix.conjTranspose (controlled (0 : Fin 2) (1 : Fin 2) matS) := by
    rw [hmat, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hc_unit, one_smul]
  rw [hconj_eq] at hconj
  rcases hconj with ⟨d, a, b, hdab⟩
  rw [cs_eq_diag, gate_X_eq_pauli (0 : Fin 2), diag_conj_pauli] at hdab
  have hb00_eq : b00 = b10 + eBit (0 : Fin 2) := by
    funext q; fin_cases q <;> simp [b00, b10, eBit, fin2_one_add_one]
  have hb01_eq : b01 = b11 + eBit (0 : Fin 2) := by
    funext q; fin_cases q <;> simp [b01, b11, eBit, fin2_one_add_one]
  have hf10 : (if b10 0 = 1 ∧ b10 1 = 1 then Complex.I else 1) = 1 := by simp [b10]
  have hf00 : (if b00 0 = 1 ∧ b00 1 = 1 then Complex.I else 1) = 1 := by simp [b00]
  have hf11 : (if b11 0 = 1 ∧ b11 1 = 1 then Complex.I else 1) = Complex.I := by simp [b11]
  have hf01 : (if b01 0 = 1 ∧ b01 1 = 1 then Complex.I else 1) = 1 := by simp [b01]
  have h10 : (1 : ℂ) = d * (if b00 = b10 + a then signBit (bitDot b b10) else 0) := by
    have h := congrFun (congrFun hdab b10) b00
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, pauliOp,
      if_pos hb00_eq, ← hb00_eq, bitDot_zero_left, signBit_zero] at h
    rw [hf10, hf00, star_one, mul_one, mul_one] at h
    exact h
  have h11 : Complex.I = d * (if b01 = b11 + a then signBit (bitDot b b11) else 0) := by
    have h := congrFun (congrFun hdab b11) b01
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, pauliOp,
      if_pos hb01_eq, ← hb01_eq, bitDot_zero_left, signBit_zero] at h
    rw [hf11, hf01, star_one, mul_one, mul_one] at h
    exact h
  have heq1 : b00 = b10 + a := by
    by_contra hne
    rw [if_neg hne, mul_zero] at h10
    exact one_ne_zero h10
  have heq2 : b01 = b11 + a := by
    by_contra hne
    rw [if_neg hne, mul_zero] at h11
    have him := congrArg Complex.im h11
    norm_num at him
  rw [if_pos heq1] at h10
  rw [if_pos heq2] at h11
  rcases fin2_cases (bitDot b b10) with hu | hu <;>
    rcases fin2_cases (bitDot b b11) with hv | hv
  · rw [hu] at h10; rw [hv] at h11
    simp only [signBit_zero, mul_one] at h10 h11
    rw [← h10] at h11
    have him := congrArg Complex.im h11
    norm_num at him
  · rw [hu] at h10; rw [hv] at h11
    simp only [signBit_zero, signBit_one, mul_one, mul_neg] at h10 h11
    rw [← h10] at h11
    have him := congrArg Complex.im h11
    norm_num at him
  · rw [hu] at h10; rw [hv] at h11
    simp only [signBit_zero, signBit_one, mul_one, mul_neg] at h10 h11
    have hd : d = -1 := neg_eq_iff_eq_neg.mp h10.symm
    rw [hd] at h11
    have him := congrArg Complex.im h11
    norm_num at him
  · rw [hu] at h10; rw [hv] at h11
    simp only [signBit_one, mul_neg, mul_one] at h10 h11
    rw [← h10] at h11
    have him := congrArg Complex.im h11
    norm_num at him

end PEqualBQP.Outside.L_bar_12.B7

namespace PEqualBQP.Outside.L_bar_12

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

private lemma col_H {n : ℕ} (q : Fin n) (U : Op n) (x y : Bits n) :
    (U * (Gate.H q).mat) x y =
      U x (Function.update y q 0) * matH 0 (y q) + U x (Function.update y q 1) * matH 1 (y q) := by
  show (U * onQubit q matH) x y = _
  have hne : ∀ (b : Fin 2) (j : Fin n), j ≠ q → Function.update y q b j = y j := by
    intro b j hj
    simp [hj]
  have h01 : Function.update y q 0 ≠ Function.update y q 1 := by
    intro h
    have := congrFun h q
    simp at this
  rw [Matrix.mul_apply, Fintype.sum_eq_add (Function.update y q 0) (Function.update y q 1) h01]
  · simp only [onQubit, Matrix.of_apply]
    rw [if_pos (hne 0), if_pos (hne 1), Function.update_self, Function.update_self]
  · intro z hz
    simp only [onQubit, Matrix.of_apply]
    rw [if_neg, mul_zero]
    intro h
    have hzq : ∀ b : Fin 2, z q = b → z = Function.update y q b := by
      intro b hb
      funext j
      by_cases hj : j = q
      · subst hj
        simp [hb]
      · simp [hj, h j hj]
    rcases fin2_cases (z q) with hb | hb
    · exact hz.1 (hzq 0 hb)
    · exact hz.2 (hzq 1 hb)

private lemma bits2_eq (x : Bits 2) : x = ![x 0, x 1] := by
  funext i
  fin_cases i <;> rfl

private lemma isq : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, sqrt2_sq]; norm_num

private lemma i2 : Complex.I ^ 2 = -1 := Complex.I_sq
private lemma i3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
private lemma i4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
private lemma i5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, i4]; ring
private lemma i6 : Complex.I ^ 6 = -1 := by rw [pow_succ, i5, Complex.I_mul_I]
private lemma i7 : Complex.I ^ 7 = -Complex.I := by rw [pow_succ, i6]; ring
private lemma i8 : Complex.I ^ 8 = 1 := by rw [pow_succ, i7]; ring_nf; rw [Complex.I_sq]; ring
private lemma i9 : Complex.I ^ 9 = Complex.I := by rw [pow_succ, i8]; ring

private lemma core :
    (Gate.H (1 : Fin 2)).mat * ((Gate.CNOT (0 : Fin 2) 1).mat * ((Gate.CNOT (1 : Fin 2) 0).mat *
      ((Gate.CNOT (0 : Fin 2) 1).mat * (Matrix.of (fun x y : Bits 2 => (1 / 2 : ℂ) *
        Complex.I ^ ((2 * (x 0 : ℕ) + (x 1 : ℕ)) * (2 * (y 0 : ℕ) + (y 1 : ℕ)))) *
          (Gate.H (0 : Fin 2)).mat)))) = controlled (0 : Fin 2) (1 : Fin 2) matS := by
  ext x y
  simp only [row_H, row_CNOT, ne_eq, Fin.reduceEq, not_false_eq_true, col_H, Matrix.of_apply,
    controlled]
  rw [bits2_eq x, bits2_eq y]
  generalize x 0 = a, x 1 = b, y 0 = d, y 1 = e
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;>
    simp (config := { decide := true }) [flipIf, matH, matS] <;>
    (try ring_nf) <;>
    (try simp only [i2, i3, i4, i5, i6, i7, i8, i9, isq]) <;>
    (try ring_nf) <;> first | done | (norm_num; done)

private lemma foldl_mul {n : ℕ} (l : Circuit n) (U : Op n) :
    l.foldl (fun U g => g.mat * U) U = Circuit.mat l * U := by
  induction l generalizing U with
  | nil => simp [Circuit.mat]
  | cons g l ih =>
    simp only [Circuit.mat, List.foldl_cons] at ih ⊢
    rw [ih, ih (g.mat * 1), mul_one, mul_assoc]

end PEqualBQP.Outside.L_bar_12

theorem PEqualBQP.Outside.L_bar_12 : ¬ (∃ (C : PEqualBQP.Circuit 2) (c : ℂ), PEqualBQP.Circuit.IsClifford C ∧ PEqualBQP.Circuit.mat C = c • Matrix.of (fun x y : PEqualBQP.Bits 2 => (1 / 2 : ℂ) * Complex.I ^ ((2 * (x 0 : ℕ) + (x 1 : ℕ)) * (2 * (y 0 : ℕ) + (y 1 : ℕ))))) := by
  rintro ⟨C, c, hC, hmat⟩
  apply PEqualBQP.Outside.L_bar_12.B7.lb7_main
  refine ⟨[PEqualBQP.Gate.H 0] ++ C ++ [PEqualBQP.Gate.CNOT 0 1, PEqualBQP.Gate.CNOT 1 0,
    PEqualBQP.Gate.CNOT 0 1, PEqualBQP.Gate.H 1], c, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hg
    rcases hg with (rfl | h) | rfl | rfl | rfl | rfl <;> first | rfl | exact hC _ h
  · rw [PEqualBQP.Circuit.mat, List.foldl_append, List.foldl_append,
      PEqualBQP.Outside.L_bar_12.foldl_mul C, hmat]
    simp only [List.foldl_cons, List.foldl_nil, mul_one]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      PEqualBQP.Outside.L_bar_12.core]
