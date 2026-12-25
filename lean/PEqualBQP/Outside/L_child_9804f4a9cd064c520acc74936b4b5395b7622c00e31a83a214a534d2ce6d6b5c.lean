import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_child_9804f4a9cd064c520acc74936b4b5395b7622c00e31a83a214a534d2ce6d6b5c

open PEqualBQP

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma fin2_one_add_one : (1 : Fin 2) + 1 = 0 := rfl

private lemma fin2_add_self (a : Fin 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma bits_add_self {n : ℕ} (a : Bits n) : a + a = 0 := by
  funext j; exact fin2_add_self (a j)

private lemma eq_add_iff {n : ℕ} (x y a : Bits n) : x = y + a ↔ y = x + a := by
  constructor
  · intro h; rw [h, add_assoc, bits_add_self, add_zero]
  · intro h; rw [h, add_assoc, bits_add_self, add_zero]

private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma sqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h; have hs := sqrt2_sq; rw [h] at hs; norm_num at hs

private lemma matH_00 : matH 0 0 = 1 / (Real.sqrt 2 : ℂ) := rfl
private lemma matH_01 : matH 0 1 = 1 / (Real.sqrt 2 : ℂ) := rfl
private lemma matH_10 : matH 1 0 = 1 / (Real.sqrt 2 : ℂ) := rfl
private lemma matH_11 : matH 1 1 = -1 / (Real.sqrt 2 : ℂ) := rfl

private lemma star_omega : star omega = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
  simp [omega, Complex.conj_ofReal]; ring

private lemma omega_mul_neg_I : omega * (-Complex.I) = star omega := by
  rw [star_omega, omega]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have h : (1 + Complex.I) * (-Complex.I) = 1 - Complex.I := by
    calc (1 + Complex.I) * (-Complex.I) = -Complex.I - Complex.I ^ 2 := by ring
      _ = -Complex.I - (-1) := by rw [hI]
      _ = 1 - Complex.I := by ring
  rw [div_mul_eq_mul_div, h]

private def signBit (b : Fin 2) : ℂ := if b = 0 then 1 else -1

private lemma signBit_add (u v : Fin 2) : signBit (u + v) = signBit u * signBit v := by
  fin_cases u <;> fin_cases v <;> simp [signBit]

private lemma signBit_zero : signBit 0 = 1 := rfl
private lemma signBit_one : signBit 1 = -1 := by simp [signBit]

private def bitDot {n : ℕ} (a b : Bits n) : Fin 2 := ∑ q, a q * b q

private lemma bitDot_comm {n : ℕ} (a b : Bits n) : bitDot a b = bitDot b a := by
  unfold bitDot; congr 1; funext q; exact mul_comm _ _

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

private lemma bitDot_val {n : ℕ} (a b : Bits n) :
    (bitDot a b).val = (∑ q, (a q : ℕ) * (b q : ℕ)) % 2 := by
  unfold bitDot
  classical
  have h : ∀ (S : Finset (Fin n)),
      ((∑ q ∈ S, a q * b q : Fin 2) : ℕ) = (∑ q ∈ S, (a q : ℕ) * (b q : ℕ)) % 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q S hq ih =>
      rw [Finset.sum_insert hq, Finset.sum_insert hq, Fin.val_add, Fin.val_mul, ih]
      simp [Nat.add_mod, Nat.mod_mod]
  exact h Finset.univ

private lemma dot_eq_true_iff {n : ℕ} (a b : Bits n) :
    PEqualBQP.dot a b = Bool.true ↔ bitDot a b = 1 := by
  unfold PEqualBQP.dot
  rw [decide_eq_true_eq, ← bitDot_val]
  constructor
  · intro h; exact Fin.ext h
  · intro h; rw [h]; rfl

private lemma dot_eq_false_iff {n : ℕ} (a b : Bits n) :
    PEqualBQP.dot a b = Bool.false ↔ bitDot a b = 0 := by
  rcases fin2_cases (bitDot a b) with h | h
  · have hnt : PEqualBQP.dot a b ≠ Bool.true := by
      intro ht; have := (dot_eq_true_iff a b).mp ht; rw [h] at this; exact absurd this (by decide)
    cases hd : PEqualBQP.dot a b
    · simp [h]
    · exact absurd hd hnt
  · have ht : PEqualBQP.dot a b = Bool.true := (dot_eq_true_iff a b).mpr h
    simp [ht, h]

private def pauliOp {n : ℕ} (a b : Bits n) : Op n :=
  Matrix.of fun x y => if y = x + a then signBit (bitDot b x) else 0

private def IsScaledPauli {n : ℕ} (M : Op n) : Prop :=
  ∃ (c : ℂ) (a b : Bits n), M = c • pauliOp a b

private lemma pauliOp_zero {n : ℕ} : pauliOp (0 : Bits n) 0 = (1 : Op n) := by
  ext x y
  simp only [pauliOp, Matrix.of_apply, add_zero, bitDot_zero_left, signBit_zero, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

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

private lemma onQubit_one {n : ℕ} (q : Fin n) : onQubit q (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    by_cases hall : ∀ j, j ≠ q → x j = y j
    · rw [if_pos hall]
      have hqne : x q ≠ y q := by
        intro hq; apply hxy; funext j; by_cases hj : j = q
        · subst hj; exact hq
        · exact hall j hj
      rw [if_neg hqne]
    · rw [if_neg hall]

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

private lemma cz_mat_diag {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    (Gate.CZ c t).mat = Matrix.diagonal (fun x : Bits n => signBit (x c * x t)) := by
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

private lemma conj_CZ {n : ℕ} (c t : Fin n) (a b : Bits n) :
    IsScaledPauli ((Gate.CZ c t).mat * pauliOp a b * Matrix.conjTranspose (Gate.CZ c t).mat) := by
  by_cases hct : c = t
  · subst hct
    have h1 : (Gate.CZ c c).mat = 1 := by ext x y; simp [Gate.mat, controlled, Matrix.one_apply]
    refine ⟨1, a, b, ?_⟩; simp [h1]
  · rw [cz_mat_diag hct, diag_conj_pauli]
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

private lemma cnot_mat_eq {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    (Gate.CNOT c t).mat = Matrix.of fun x y : Bits n => if y = cnotLin c t x then 1 else 0 := by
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

private lemma cnot_conjTranspose {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    Matrix.conjTranspose (Gate.CNOT c t).mat = (Gate.CNOT c t).mat := by
  rw [cnot_mat_eq hct]; ext x y; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : x = cnotLin c t y ↔ y = cnotLin c t x := by
    constructor
    · intro h; rw [h, cnotLin_invol hct]
    · intro h; rw [h, cnotLin_invol hct]
  by_cases h : y = cnotLin c t x
  · rw [if_pos (hiff.mpr h), if_pos h]; simp
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; simp

private lemma conj_CNOT {n : ℕ} (c t : Fin n) (a b : Bits n) :
    IsScaledPauli ((Gate.CNOT c t).mat * pauliOp a b * Matrix.conjTranspose (Gate.CNOT c t).mat) := by
  by_cases hct : c = t
  · subst hct
    have h1 : (Gate.CNOT c c).mat = 1 := by ext x y; simp [Gate.mat, controlled, Matrix.one_apply]
    refine ⟨1, a, b, ?_⟩; simp [h1]
  · rw [cnot_conjTranspose hct, cnot_mat_eq hct]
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
    have hassoc : Circuit.mat K * g.mat * M *
        (Matrix.conjTranspose g.mat * Matrix.conjTranspose (Circuit.mat K)) =
        Circuit.mat K * (g.mat * M * Matrix.conjTranspose g.mat) *
        Matrix.conjTranspose (Circuit.mat K) := by
      simp [Matrix.mul_assoc]
    rw [hassoc]
    exact ih (fun g' hg' => hK g' (List.mem_cons_of_mem g hg'))
      (conj_clifford_gate g (hK g (List.mem_cons_self ..)) hM)

/-! ## Unitarity of Clifford gates and circuits -/

private lemma clifford_gate_unitary {n : ℕ} (g : Gate n) (hg : g.isT = false) :
    g.mat * Matrix.conjTranspose g.mat = 1 ∧ Matrix.conjTranspose g.mat * g.mat = 1 := by
  have h1q : ∀ (q : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ),
      A * Matrix.conjTranspose A = 1 → Matrix.conjTranspose A * A = 1 →
      onQubit q A * Matrix.conjTranspose (onQubit q A) = 1 ∧
      Matrix.conjTranspose (onQubit q A) * onQubit q A = 1 := by
    intro q A h1 h2
    rw [onQubit_conjTranspose, onQubit_mul, onQubit_mul, h1, h2, onQubit_one]
    exact ⟨rfl, rfl⟩
  cases g with
  | T _ => simp [Gate.isT] at hg
  | Tdg _ => simp [Gate.isT] at hg
  | H q =>
    apply h1q q matH
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          matH_00, matH_01, matH_10, matH_11, Matrix.one_apply]
      all_goals (have hs2 := sqrt2_sq; have hsne := sqrt2_ne_zero; field_simp [hsne] <;> ring_nf <;> (try simp only [hs2]) <;> ring)
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          matH_00, matH_01, matH_10, matH_11, Matrix.one_apply]
      all_goals (have hs2 := sqrt2_sq; have hsne := sqrt2_ne_zero; field_simp [hsne] <;> ring_nf <;> (try simp only [hs2]) <;> ring)
  | S q =>
    apply h1q q matS
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, matS, Matrix.one_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, matS, Matrix.one_apply]
  | Sdg q =>
    apply h1q q matSdg
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, matSdg, Matrix.one_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, matSdg, Matrix.one_apply]
  | X q =>
    apply h1q q matX
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, matX, Matrix.one_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, matX, Matrix.one_apply]
  | Z q =>
    apply h1q q matZ
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, matZ, Matrix.one_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, matZ, Matrix.one_apply]
  | CNOT c t =>
    by_cases hct : c = t
    · subst hct
      have h1 : (Gate.CNOT c c).mat = 1 := by ext x y; simp [Gate.mat, controlled, Matrix.one_apply]
      simp [h1]
    · rw [cnot_conjTranspose hct]
      have hsq : (Gate.CNOT c t).mat * (Gate.CNOT c t).mat = 1 := by
        rw [cnot_mat_eq hct]
        ext x y
        rw [Matrix.mul_apply, Finset.sum_eq_single (cnotLin c t x)]
        · simp only [Matrix.of_apply, ite_true, one_mul, cnotLin_invol hct, Matrix.one_apply]
          by_cases h : x = y
          · subst h; simp
          · simp [h, Ne.symm h]
        · intro z _ hz; simp [Matrix.of_apply, hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact ⟨hsq, hsq⟩
  | CZ c t =>
    by_cases hct : c = t
    · subst hct
      have h1 : (Gate.CZ c c).mat = 1 := by ext x y; simp [Gate.mat, controlled, Matrix.one_apply]
      simp [h1]
    · rw [cz_mat_diag hct]
      have hdag : Matrix.conjTranspose (Matrix.diagonal (fun x : Bits n => signBit (x c * x t))) =
          Matrix.diagonal (fun x : Bits n => signBit (x c * x t)) := by
        ext x y; simp only [Matrix.conjTranspose_apply, Matrix.diagonal, Matrix.of_apply]
        by_cases h : x = y
        · subst h; simp only [ite_true]; unfold signBit; split_ifs <;> simp
        · simp [h, Ne.symm h]
      rw [hdag]
      have hsq : Matrix.diagonal (fun x : Bits n => signBit (x c * x t)) *
          Matrix.diagonal (fun x : Bits n => signBit (x c * x t)) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext x y; simp only [Matrix.diagonal, Matrix.of_apply, Matrix.one_apply]
        by_cases h : x = y
        · subst h; simp only [ite_true]; unfold signBit; split_ifs <;> norm_num
        · simp [h]
      exact ⟨hsq, hsq⟩

private lemma clifford_circuit_unitary {n : ℕ} (K : Circuit n) (hK : K.IsClifford) :
    Circuit.mat K * Matrix.conjTranspose (Circuit.mat K) = 1 ∧
    Matrix.conjTranspose (Circuit.mat K) * Circuit.mat K = 1 := by
  induction K with
  | nil => simp [Circuit.mat]
  | cons g K ih =>
    have hK' : Circuit.IsClifford K := fun g' hg' => hK g' (List.mem_cons_of_mem g hg')
    rcases ih hK' with ⟨hK1, hK2⟩
    rcases clifford_gate_unitary g (hK g (List.mem_cons_self ..)) with ⟨hg1, hg2⟩
    rw [circuit_mat_cons, Matrix.conjTranspose_mul]
    constructor
    · calc Circuit.mat K * g.mat * (Matrix.conjTranspose g.mat * Matrix.conjTranspose (Circuit.mat K))
          = Circuit.mat K * (g.mat * Matrix.conjTranspose g.mat) * Matrix.conjTranspose (Circuit.mat K) := by
              simp [Matrix.mul_assoc]
        _ = Circuit.mat K * Matrix.conjTranspose (Circuit.mat K) := by rw [hg1, mul_one]
        _ = 1 := hK1
    · calc Matrix.conjTranspose g.mat * Matrix.conjTranspose (Circuit.mat K) * (Circuit.mat K * g.mat)
          = Matrix.conjTranspose g.mat * (Matrix.conjTranspose (Circuit.mat K) * Circuit.mat K) * g.mat := by
              simp [Matrix.mul_assoc]
        _ = Matrix.conjTranspose g.mat * g.mat := by rw [hK2, mul_one]
        _ = 1 := hg2

/-! ## Hermitian signed Paulis (`x3`) and T-rotations (`x4`) -/

private def hPauli {n : ℕ} (a b : Bits n) (s : Bool) : Op n :=
  Matrix.of fun (x y : Bits n) =>
    if x = y + a then
      (if PEqualBQP.dot a b = Bool.true then Complex.I else (1 : ℂ)) *
      if PEqualBQP.dot b y = s then (1 : ℂ) else (-1 : ℂ)
    else (0 : ℂ)

private def hPhase {n : ℕ} (a b : Bits n) (s : Bool) : ℂ :=
  (if PEqualBQP.dot a b = Bool.true then Complex.I else 1) *
  (if s = true then -1 else 1) *
  signBit (bitDot b a)

private lemma hPauli_eq_smul {n : ℕ} (a b : Bits n) (s : Bool) :
    hPauli a b s = hPhase a b s • pauliOp a b := by
  ext x y
  simp only [hPauli, hPhase, pauliOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : x = y + a
  · have h' : y = x + a := (eq_add_iff x y a).mp h
    rw [if_pos h, if_pos h']
    have hdot_y : bitDot b y = bitDot b x + bitDot b a := by
      rw [h', bitDot_add_right]
    have hdot_ab : bitDot a b = bitDot b a := bitDot_comm a b
    rcases fin2_cases (bitDot b a) with hba | hba
    · have hab0 : bitDot a b = 0 := by rw [hdot_ab, hba]
      have hdab : PEqualBQP.dot a b = Bool.false := (dot_eq_false_iff a b).mpr hab0
      rcases fin2_cases (bitDot b x) with hbx | hbx
      · have hby : bitDot b y = 0 := by rw [hdot_y, hbx, hba]; decide
        have hdby : PEqualBQP.dot b y = Bool.false := (dot_eq_false_iff b y).mpr hby
        cases s <;> simp [hdab, hdby, hba, hbx, signBit]
      · have hby : bitDot b y = 1 := by rw [hdot_y, hbx, hba]; decide
        have hdby : PEqualBQP.dot b y = Bool.true := (dot_eq_true_iff b y).mpr hby
        cases s <;> simp [hdab, hdby, hba, hbx, signBit]
    · have hab1 : bitDot a b = 1 := by rw [hdot_ab, hba]
      have hdab : PEqualBQP.dot a b = Bool.true := (dot_eq_true_iff a b).mpr hab1
      rcases fin2_cases (bitDot b x) with hbx | hbx
      · have hby : bitDot b y = 1 := by rw [hdot_y, hbx, hba]; decide
        have hdby : PEqualBQP.dot b y = Bool.true := (dot_eq_true_iff b y).mpr hby
        cases s <;> simp [hdab, hdby, hba, hbx, signBit]
      · have hby : bitDot b y = 0 := by rw [hdot_y, hbx, hba]; decide
        have hdby : PEqualBQP.dot b y = Bool.false := (dot_eq_false_iff b y).mpr hby
        cases s <;> simp [hdab, hdby, hba, hbx, signBit]
  · have h' : y ≠ x + a := fun hy => h ((eq_add_iff x y a).mpr hy)
    rw [if_neg h, if_neg h', mul_zero]

private lemma hPhase_sq_mul_signBit {n : ℕ} (a b : Bits n) (s : Bool) :
    hPhase a b s * hPhase a b s * signBit (bitDot b a) = 1 := by
  unfold hPhase
  have hdot_ab : bitDot a b = bitDot b a := bitDot_comm a b
  rcases fin2_cases (bitDot b a) with hba | hba
  · have hdab : PEqualBQP.dot a b = Bool.false := (dot_eq_false_iff a b).mpr (by rw [hdot_ab, hba])
    cases s <;> simp [hdab, hba, signBit]
  · have hdab : PEqualBQP.dot a b = Bool.true := (dot_eq_true_iff a b).mpr (by rw [hdot_ab, hba])
    cases s <;> simp [hdab, hba, signBit]

private lemma hPhase_ne_zero {n : ℕ} (a b : Bits n) (s : Bool) : hPhase a b s ≠ 0 := by
  intro h
  have h1 := hPhase_sq_mul_signBit a b s
  rw [h] at h1
  norm_num at h1

private lemma hPauli_sq {n : ℕ} (a b : Bits n) (s : Bool) :
    hPauli a b s * hPauli a b s = 1 := by
  rw [hPauli_eq_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliOp_mul, smul_smul,
    bits_add_self, bits_add_self, pauliOp_zero]
  have hcoef : hPhase a b s * hPhase a b s * signBit (bitDot b a) = 1 :=
    hPhase_sq_mul_signBit a b s
  rw [show hPhase a b s * hPhase a b s * signBit (bitDot b a) = 1 from hcoef, one_smul]

private lemma hPauli_neg {n : ℕ} (a b : Bits n) :
    (-1 : ℂ) • hPauli a b false = hPauli a b true := by
  rw [hPauli_eq_smul, hPauli_eq_smul, smul_smul]
  congr 1
  unfold hPhase
  by_cases h : PEqualBQP.dot a b = Bool.true <;> simp [h]

private def pauliSet (n : ℕ) : Set (Op n) :=
  {M : Op n | ∃ (a b : Bits n) (s : Bool), M = hPauli a b s}

private def rotSet (n : ℕ) : Set (Op n) :=
  {M : Op n | ∃ P ∈ pauliSet n,
    M = (((1 : ℂ) + PEqualBQP.omega) / (2 : ℂ)) • (1 : Op n) +
        (((1 : ℂ) - PEqualBQP.omega) / (2 : ℂ)) • P}

private lemma conj_clifford_pauliSet {n : ℕ} (K : Circuit n) (hK : K.IsClifford)
    {P : Op n} (hP : P ∈ pauliSet n) :
    Circuit.mat K * P * Matrix.conjTranspose (Circuit.mat K) ∈ pauliSet n := by
  rcases hP with ⟨a, b, s, rfl⟩
  have hsp : IsScaledPauli (hPauli a b s) :=
    ⟨hPhase a b s, a, b, hPauli_eq_smul a b s⟩
  rcases conj_clifford_circuit K hK hsp with ⟨c, a', b', hQ⟩
  set Q := Circuit.mat K * hPauli a b s * Matrix.conjTranspose (Circuit.mat K)
  rcases clifford_circuit_unitary K hK with ⟨hK1, hK2⟩
  have hQsq : Q * Q = 1 := by
    dsimp only [Q]
    calc Circuit.mat K * hPauli a b s * Matrix.conjTranspose (Circuit.mat K) *
          (Circuit.mat K * hPauli a b s * Matrix.conjTranspose (Circuit.mat K))
        = Circuit.mat K * hPauli a b s * (Matrix.conjTranspose (Circuit.mat K) * Circuit.mat K) *
          hPauli a b s * Matrix.conjTranspose (Circuit.mat K) := by simp [Matrix.mul_assoc]
      _ = Circuit.mat K * (hPauli a b s * hPauli a b s) * Matrix.conjTranspose (Circuit.mat K) := by
          rw [hK2, mul_one]; simp [Matrix.mul_assoc]
      _ = Circuit.mat K * Matrix.conjTranspose (Circuit.mat K) := by rw [hPauli_sq, mul_one]
      _ = 1 := hK1
  let lam : ℂ := c / hPhase a' b' false
  have hQlam : Q = lam • hPauli a' b' false := by
    rw [hQ, hPauli_eq_smul, smul_smul]
    congr 1
    dsimp only [lam]
    exact (div_mul_cancel₀ c (hPhase_ne_zero a' b' false)).symm
  have hlam2 : lam * lam = 1 := by
    have h1 : (lam * lam) • (1 : Op n) = 1 := by
      calc (lam * lam) • (1 : Op n)
          = (lam * lam) • (hPauli a' b' false * hPauli a' b' false) := by rw [hPauli_sq]
        _ = (lam • hPauli a' b' false) * (lam • hPauli a' b' false) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = Q * Q := by rw [← hQlam]
        _ = 1 := hQsq
    have h00 := congrFun (congrFun h1 0) 0
    simpa [Matrix.smul_apply, Matrix.one_apply] using h00
  have hlam_cases : lam = 1 ∨ lam = -1 := by
    have h0 : (lam - 1) * (lam + 1) = 0 := by
      calc (lam - 1) * (lam + 1) = lam * lam - 1 := by ring
        _ = 1 - 1 := by rw [hlam2]
        _ = 0 := by ring
    rcases mul_eq_zero.mp h0 with h | h
    · left; exact sub_eq_zero.mp h
    · right; exact eq_neg_of_add_eq_zero_left h
  rcases hlam_cases with h1 | h1
  · refine ⟨a', b', false, ?_⟩
    rw [h1, one_smul] at hQlam
    exact hQlam
  · refine ⟨a', b', true, ?_⟩
    rw [h1, hPauli_neg] at hQlam
    exact hQlam

private lemma gate_Z_eq_hPauli {n : ℕ} (q : Fin n) :
    (Gate.Z q).mat = hPauli 0 (eBit q) false := by
  rw [gate_Z_eq_pauli, hPauli_eq_smul]
  have hph : hPhase (0 : Bits n) (eBit q) false = 1 := by
    unfold hPhase
    have h0 : bitDot (0 : Bits n) (eBit q) = 0 := bitDot_zero_left _
    have h0' : bitDot (eBit q) (0 : Bits n) = 0 := by rw [bitDot_comm, h0]
    have hd : PEqualBQP.dot (0 : Bits n) (eBit q) = Bool.false := (dot_eq_false_iff _ _).mpr h0
    simp [hd, h0', signBit]
  rw [hph, one_smul]

private lemma gate_T_mem_rotSet {n : ℕ} (q : Fin n) :
    (Gate.T q).mat ∈ rotSet n := by
  refine ⟨(Gate.Z q).mat, ⟨0, eBit q, false, gate_Z_eq_hPauli q⟩, ?_⟩
  have hT : (Gate.T q).mat = Matrix.diagonal (fun x : Bits n => if x q = 0 then 1 else omega) :=
    onQubit_diag q 1 omega
  have hZ : (Gate.Z q).mat = Matrix.diagonal (fun x : Bits n => if x q = 0 then 1 else -1) :=
    onQubit_diag q 1 (-1)
  rw [hT, hZ]
  ext x y
  simp only [Matrix.diagonal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true]
    rcases fin2_cases (x q) with h | h <;> simp [h] <;> ring
  · simp [hxy]

private lemma gate_Tdg_eq_T_mul_Sdg {n : ℕ} (q : Fin n) :
    (Gate.Tdg q).mat = (Gate.T q).mat * (Gate.Sdg q).mat := by
  simp only [Gate.mat, onQubit_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, matT, matSdg, matTdg]
  rw [← Complex.star_def, ← omega_mul_neg_I]
  ring

private lemma conj_clifford_rotSet {n : ℕ} (K : Circuit n) (hK : K.IsClifford)
    {R : Op n} (hR : R ∈ rotSet n) :
    Circuit.mat K * R * Matrix.conjTranspose (Circuit.mat K) ∈ rotSet n := by
  rcases hR with ⟨P, hP, rfl⟩
  rcases clifford_circuit_unitary K hK with ⟨hK1, _⟩
  refine ⟨Circuit.mat K * P * Matrix.conjTranspose (Circuit.mat K),
    conj_clifford_pauliSet K hK hP, ?_⟩
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hK1]

private lemma factor_circuit {n : ℕ} (C : Circuit n) :
    ∃ (L : List (Op n)) (K : Circuit n),
      K.IsClifford ∧
      L.length = Circuit.tCount C ∧
      (∀ M ∈ L, M ∈ rotSet n) ∧
      Circuit.mat C = L.prod * Circuit.mat K := by
  induction C with
  | nil =>
    refine ⟨[], [], fun _ hm => by simp at hm, rfl, fun _ hm => by simp at hm, ?_⟩
    simp [Circuit.mat]
  | cons g C ih =>
    rcases ih with ⟨L, K, hK, hlen, hmem, hmat⟩
    rcases clifford_circuit_unitary K hK with ⟨_, hK2⟩
    cases hg : g.isT
    · refine ⟨L, g :: K, ?_, ?_, hmem, ?_⟩
      · intro g' hg'
        simp only [List.mem_cons] at hg'
        rcases hg' with rfl | hm
        · exact hg
        · exact hK g' hm
      · simp [Circuit.tCount, List.countP_cons, hg, hlen]
      · rw [circuit_mat_cons, circuit_mat_cons, hmat, Matrix.mul_assoc]
    · cases g with
      | T q =>
        let R : Op n := Circuit.mat K * (Gate.T q).mat * Matrix.conjTranspose (Circuit.mat K)
        have hR : R ∈ rotSet n := conj_clifford_rotSet K hK (gate_T_mem_rotSet q)
        refine ⟨L ++ [R], K, hK, ?_, ?_, ?_⟩
        · simp [Circuit.tCount, List.countP_cons, Gate.isT, hlen]
        · intro M hM
          simp only [List.mem_append, List.mem_singleton] at hM
          rcases hM with hm | rfl
          · exact hmem M hm
          · exact hR
        · rw [circuit_mat_cons, hmat, List.prod_append, List.prod_singleton]
          dsimp only [R]
          calc L.prod * Circuit.mat K * (Gate.T q).mat
              = L.prod * (Circuit.mat K * (Gate.T q).mat) * 1 := by simp [Matrix.mul_assoc]
            _ = L.prod * (Circuit.mat K * (Gate.T q).mat) *
                (Matrix.conjTranspose (Circuit.mat K) * Circuit.mat K) := by rw [hK2]
            _ = L.prod * (Circuit.mat K * (Gate.T q).mat * Matrix.conjTranspose (Circuit.mat K)) *
                Circuit.mat K := by simp [Matrix.mul_assoc]
      | Tdg q =>
        let R : Op n := Circuit.mat K * (Gate.T q).mat * Matrix.conjTranspose (Circuit.mat K)
        have hR : R ∈ rotSet n := conj_clifford_rotSet K hK (gate_T_mem_rotSet q)
        refine ⟨L ++ [R], Gate.Sdg q :: K, ?_, ?_, ?_, ?_⟩
        · intro g' hg'
          simp only [List.mem_cons] at hg'
          rcases hg' with rfl | hm
          · rfl
          · exact hK g' hm
        · simp [Circuit.tCount, List.countP_cons, Gate.isT, hlen]
        · intro M hM
          simp only [List.mem_append, List.mem_singleton] at hM
          rcases hM with hm | rfl
          · exact hmem M hm
          · exact hR
        · rw [circuit_mat_cons, circuit_mat_cons, hmat, gate_Tdg_eq_T_mul_Sdg,
            List.prod_append, List.prod_singleton]
          dsimp only [R]
          calc L.prod * Circuit.mat K * ((Gate.T q).mat * (Gate.Sdg q).mat)
              = L.prod * (Circuit.mat K * (Gate.T q).mat) * 1 * (Gate.Sdg q).mat := by
                  simp [Matrix.mul_assoc]
            _ = L.prod * (Circuit.mat K * (Gate.T q).mat) *
                (Matrix.conjTranspose (Circuit.mat K) * Circuit.mat K) * (Gate.Sdg q).mat := by
                  rw [hK2]
            _ = L.prod * (Circuit.mat K * (Gate.T q).mat * Matrix.conjTranspose (Circuit.mat K)) *
                (Circuit.mat K * (Gate.Sdg q).mat) := by simp [Matrix.mul_assoc]
      | H _ | S _ | Sdg _ | X _ | Z _ | CNOT _ _ | CZ _ _ => simp [Gate.isT] at hg

end PEqualBQP.Outside.L_child_9804f4a9cd064c520acc74936b4b5395b7622c00e31a83a214a534d2ce6d6b5c

theorem PEqualBQP.Outside.L_child_9804f4a9cd064c520acc74936b4b5395b7622c00e31a83a214a534d2ce6d6b5c :
    ∀ (x1 : ℕ) (x2 : PEqualBQP.Circuit x1),
      have x3 : Set (PEqualBQP.Op x1) :=
        {x3 : PEqualBQP.Op x1 |
          ∃ (x4 : PEqualBQP.Bits x1) (x5 : PEqualBQP.Bits x1) (x6 : Bool),
            x3 = Matrix.of fun (x7 x8 : PEqualBQP.Bits x1) =>
              if x7 = x8 + x4 then
                (if PEqualBQP.dot x4 x5 = Bool.true then Complex.I else (1 : ℂ)) *
                if PEqualBQP.dot x5 x8 = x6 then (1 : ℂ) else (-1 : ℂ)
              else (0 : ℂ)};
      have x4 : Set (PEqualBQP.Op x1) :=
        {x4 : PEqualBQP.Op x1 |
          ∃ x5 ∈ x3,
            x4 = (((1 : ℂ) + PEqualBQP.omega) / (2 : ℂ)) • (1 : PEqualBQP.Op x1) +
                 (((1 : ℂ) - PEqualBQP.omega) / (2 : ℂ)) • x5};
      ∃ (x5 : List (PEqualBQP.Op x1)) (x6 : PEqualBQP.Op x1),
        x5.length = x2.tCount ∧
        (∀ x7 ∈ x5, x7 ∈ x4) ∧
        (∀ x7 ∈ x3, ∃ x9 ∈ x3, x6 * x7 = x9 * x6) ∧
        x2.mat = x5.prod * x6 := by
  intro n C
  rcases PEqualBQP.Outside.L_child_9804f4a9cd064c520acc74936b4b5395b7622c00e31a83a214a534d2ce6d6b5c.factor_circuit C with ⟨L, K, hK, hlen, hmem, hmat⟩
  rcases PEqualBQP.Outside.L_child_9804f4a9cd064c520acc74936b4b5395b7622c00e31a83a214a534d2ce6d6b5c.clifford_circuit_unitary K hK with ⟨_, hK2⟩
  refine ⟨L, PEqualBQP.Circuit.mat K, hlen, hmem, ?_, hmat⟩
  intro P hP
  refine ⟨PEqualBQP.Circuit.mat K * P * Matrix.conjTranspose (PEqualBQP.Circuit.mat K),
    PEqualBQP.Outside.L_child_9804f4a9cd064c520acc74936b4b5395b7622c00e31a83a214a534d2ce6d6b5c.conj_clifford_pauliSet K hK hP, ?_⟩
  calc PEqualBQP.Circuit.mat K * P
      = PEqualBQP.Circuit.mat K * P * 1 := by rw [mul_one]
    _ = PEqualBQP.Circuit.mat K * P *
        (Matrix.conjTranspose (PEqualBQP.Circuit.mat K) * PEqualBQP.Circuit.mat K) := by rw [hK2]
    _ = PEqualBQP.Circuit.mat K * P * Matrix.conjTranspose (PEqualBQP.Circuit.mat K) *
        PEqualBQP.Circuit.mat K := by simp [Matrix.mul_assoc]
