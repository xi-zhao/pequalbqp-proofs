import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_bar_2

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

private lemma isScaledPauli_monomial {n : ℕ} {M : Op n} (hM : IsScaledPauli M)
    (x y₁ y₂ : Bits n) (h1 : M x y₁ ≠ 0) (h2 : M x y₂ ≠ 0) : y₁ = y₂ := by
  rcases hM with ⟨c, a, b, rfl⟩
  simp only [Matrix.smul_apply, smul_eq_mul, pauliOp, Matrix.of_apply] at h1 h2
  have hy1 : y₁ = x + a := by by_contra hne; simp [hne] at h1
  have hy2 : y₂ = x + a := by by_contra hne; simp [hne] at h2
  exact hy1.trans hy2.symm

end PEqualBQP.Outside.L_bar_2

theorem PEqualBQP.Outside.L_bar_2 :
    ¬ (∀ D : PEqualBQP.Circuit 2, D.IsClifford →
      ∃ K : PEqualBQP.Circuit 2, K.IsClifford ∧
        K.mat = PEqualBQP.Circuit.mat ([.T 0] ++ D ++ [.Tdg 0])) := by
  intro hall
  have hHcl : PEqualBQP.Circuit.IsClifford ([PEqualBQP.Gate.H (0 : Fin 2)] : PEqualBQP.Circuit 2) := by
    intro g hg; simp at hg; subst hg; rfl
  rcases hall [.H 0] hHcl with ⟨K, hKcl, hKmat⟩
  have hX : PEqualBQP.Outside.L_bar_2.IsScaledPauli (PEqualBQP.Gate.X (0 : Fin 2)).mat :=
    ⟨1, PEqualBQP.Outside.L_bar_2.eBit 0, 0, by
      rw [one_smul, PEqualBQP.Outside.L_bar_2.gate_X_eq_pauli]⟩
  have hconj := PEqualBQP.Outside.L_bar_2.conj_clifford_circuit K hKcl hX
  rw [hKmat] at hconj
  set U := PEqualBQP.Circuit.mat ([.T 0] ++ [.H 0] ++ [.Tdg 0] : PEqualBQP.Circuit 2)
  have hUeq : U = PEqualBQP.onQubit (0 : Fin 2) (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT) := by
    change PEqualBQP.Circuit.mat ([.T 0, .H 0, .Tdg 0] : PEqualBQP.Circuit 2) = _
    simp only [PEqualBQP.Circuit.mat, List.foldl, PEqualBQP.Gate.mat, mul_one]
    rw [PEqualBQP.Outside.L_bar_2.onQubit_mul, PEqualBQP.Outside.L_bar_2.onQubit_mul,
      Matrix.mul_assoc]
  have hM : U * (PEqualBQP.Gate.X (0 : Fin 2)).mat * Matrix.conjTranspose U =
      PEqualBQP.onQubit (0 : Fin 2)
        (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT * PEqualBQP.matX *
         Matrix.conjTranspose (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT)) := by
    rw [hUeq, PEqualBQP.Outside.L_bar_2.onQubit_conjTranspose]
    change PEqualBQP.onQubit 0 _ * PEqualBQP.onQubit 0 PEqualBQP.matX * PEqualBQP.onQubit 0 _ = _
    rw [PEqualBQP.Outside.L_bar_2.onQubit_mul, PEqualBQP.Outside.L_bar_2.onQubit_mul]
  rw [hM] at hconj
  let b0 : PEqualBQP.Bits 2 := fun _ => 0
  let b1 : PEqualBQP.Bits 2 := PEqualBQP.Outside.L_bar_2.eBit 0
  have h01 : b0 ≠ b1 := by
    intro h; have := congrFun h 0
    simp [b0, b1, PEqualBQP.Outside.L_bar_2.eBit] at this
  have hA : (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT * PEqualBQP.matX *
      Matrix.conjTranspose (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT)) 0 0 ≠ 0 ∧
      (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT * PEqualBQP.matX *
      Matrix.conjTranspose (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT)) 0 1 ≠ 0 := by
    have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := PEqualBQP.Outside.L_bar_2.sqrt2_sq
    have hsne : (Real.sqrt 2 : ℂ) ≠ 0 := PEqualBQP.Outside.L_bar_2.sqrt2_ne_zero
    have h00 : (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT * PEqualBQP.matX *
        Matrix.conjTranspose (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT)) 0 0 =
        1 / (Real.sqrt 2 : ℂ) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        PEqualBQP.Outside.L_bar_2.matT_00, PEqualBQP.Outside.L_bar_2.matT_01,
        PEqualBQP.Outside.L_bar_2.matT_10, PEqualBQP.Outside.L_bar_2.matT_11,
        PEqualBQP.Outside.L_bar_2.matTdg_00, PEqualBQP.Outside.L_bar_2.matTdg_01,
        PEqualBQP.Outside.L_bar_2.matTdg_10, PEqualBQP.Outside.L_bar_2.matTdg_11,
        PEqualBQP.Outside.L_bar_2.matH_00, PEqualBQP.Outside.L_bar_2.matH_01,
        PEqualBQP.Outside.L_bar_2.matH_10, PEqualBQP.Outside.L_bar_2.matH_11,
        PEqualBQP.Outside.L_bar_2.matX_00, PEqualBQP.Outside.L_bar_2.matX_01,
        PEqualBQP.Outside.L_bar_2.matX_10, PEqualBQP.Outside.L_bar_2.matX_11,
        PEqualBQP.omega]
      field_simp [hsne]
      ring_nf
      simp only [hs2]
    have h01' : (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT * PEqualBQP.matX *
        Matrix.conjTranspose (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT)) 0 1 =
        (-1 + Complex.I) / 2 := by
      have hs4 : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
        calc (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 := by ring
          _ = 2 ^ 2 := by rw [hs2]
          _ = 4 := by norm_num
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        PEqualBQP.Outside.L_bar_2.matT_00, PEqualBQP.Outside.L_bar_2.matT_01,
        PEqualBQP.Outside.L_bar_2.matT_10, PEqualBQP.Outside.L_bar_2.matT_11,
        PEqualBQP.Outside.L_bar_2.matTdg_00, PEqualBQP.Outside.L_bar_2.matTdg_01,
        PEqualBQP.Outside.L_bar_2.matTdg_10, PEqualBQP.Outside.L_bar_2.matTdg_11,
        PEqualBQP.Outside.L_bar_2.matH_00, PEqualBQP.Outside.L_bar_2.matH_01,
        PEqualBQP.Outside.L_bar_2.matH_10, PEqualBQP.Outside.L_bar_2.matH_11,
        PEqualBQP.Outside.L_bar_2.matX_00, PEqualBQP.Outside.L_bar_2.matX_01,
        PEqualBQP.Outside.L_bar_2.matX_10, PEqualBQP.Outside.L_bar_2.matX_11,
        PEqualBQP.omega]
      field_simp [hsne]
      ring_nf
      simp only [Complex.I_sq, hs4]
      ring
    constructor
    · rw [h00]; exact one_div_ne_zero hsne
    · rw [h01']; intro h
      have hre := congrArg Complex.re h
      norm_num at hre
  have he1 : PEqualBQP.onQubit (0 : Fin 2)
      (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT * PEqualBQP.matX *
       Matrix.conjTranspose (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT)) b0 b0 ≠ 0 := by
    have hval : PEqualBQP.onQubit (0 : Fin 2)
        (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT * PEqualBQP.matX *
         Matrix.conjTranspose (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT)) b0 b0 =
        (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT * PEqualBQP.matX *
         Matrix.conjTranspose (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT)) 0 0 := by
      simp [PEqualBQP.onQubit, b0]
    rw [hval]
    exact hA.1
  have he2 : PEqualBQP.onQubit (0 : Fin 2)
      (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT * PEqualBQP.matX *
       Matrix.conjTranspose (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT)) b0 b1 ≠ 0 := by
    have hval : PEqualBQP.onQubit (0 : Fin 2)
        (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT * PEqualBQP.matX *
         Matrix.conjTranspose (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT)) b0 b1 =
        (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT * PEqualBQP.matX *
         Matrix.conjTranspose (PEqualBQP.matTdg * PEqualBQP.matH * PEqualBQP.matT)) 0 1 := by
      simp only [PEqualBQP.onQubit, Matrix.of_apply, b0, b1, PEqualBQP.Outside.L_bar_2.eBit]
      have hall : ∀ j : Fin 2, j ≠ 0 → (0 : Fin 2) = if j = 0 then 1 else 0 := by
        intro j hj; simp [hj]
      rw [if_pos hall]
      simp
    rw [hval]
    exact hA.2
  exact h01 (PEqualBQP.Outside.L_bar_2.isScaledPauli_monomial hconj b0 b0 b1 he1 he2)
