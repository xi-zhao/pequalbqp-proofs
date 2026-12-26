import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

-- The Clifford conjugation and unitarity lemmas through clifford_circuit_unitary
-- are adapted from pequalbqp-proofs, L_bar_10.lean, Apache-2.0,
-- Copyright 2026 OneMoreBench contributors. We use them here to test the
-- Pauli symmetries of a state and derive its exact stabilizer rank.
namespace PEqualBQP.Outside.L_sim_32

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

private lemma fin2_add_self (a : Fin 2) : a + a = 0 := by
  fin_cases a <;> decide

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

private lemma bitDot_zero_right {n : ℕ} (a : Bits n) : bitDot a 0 = 0 := by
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
    · rw [ite_eq_left h, ite_eq_left h, bitDot_add_right, bitDot_add_left, signBit_add, signBit_add]
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
  · intro z _ hz
    rw [ite_eq_right hz, zero_mul]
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
      rw [ite_eq_left hxy, ite_eq_left h0x, ite_eq_left h1x, ite_eq_left h0y, ite_eq_left h1y]
    · intro z hz
      have : ¬ ∀ j, j ≠ q → x j = z j := fun h => hz fun j hj => (h j hj).symm
      simp only [onQubit, Matrix.of_apply]; rw [ite_eq_right this, zero_mul]
  · simp only [onQubit, Matrix.of_apply]; rw [ite_eq_right hxy]
    apply Finset.sum_eq_zero; intro z _
    by_cases hxz : ∀ j, j ≠ q → x j = z j
    · have hzy : ¬ ∀ j, j ≠ q → z j = y j :=
        fun h => hxy fun j hj => (hxz j hj).trans (h j hj)
      rw [ite_eq_right hzy, mul_zero]
    · rw [ite_eq_right hxz, zero_mul]

private lemma onQubit_conjTranspose {n : ℕ} (q : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.conjTranspose (onQubit q A) = onQubit q (Matrix.conjTranspose A) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, onQubit, Matrix.of_apply]
  by_cases h : ∀ j, j ≠ q → x j = y j
  · have h' : ∀ j, j ≠ q → y j = x j := fun j hj => (h j hj).symm
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : ¬ ∀ j, j ≠ q → y j = x j := fun hy => h (fun j hj => (hy j hj).symm)
    rw [ite_eq_right h', ite_eq_right h]; simp

private lemma gate_X_eq_pauli {n : ℕ} (q : Fin n) :
    (Gate.X q).mat = pauliOp (eBit q) 0 := by
  ext x y
  simp only [Gate.mat, onQubit, pauliOp, Matrix.of_apply, bitDot_zero_left, signBit_zero]
  by_cases hxy : ∀ j, j ≠ q → x j = y j
  · rw [ite_eq_left hxy]
    rcases fin2_cases (x q) with hx | hx <;> rcases fin2_cases (y q) with hy | hy
    · have hne : y ≠ x + eBit q := by
        intro h; have := congrFun h q; simp [eBit, hx, hy] at this
      rw [ite_eq_right hne]; simp [matX, hx, hy]
    · have heq : y = x + eBit q := by
        funext j; by_cases hj : j = q
        · subst hj; simp [eBit, hx, hy]
        · simp [eBit, hj, (hxy j hj).symm]
      rw [ite_eq_left heq]; simp [matX, hx, hy]
    · have heq : y = x + eBit q := by
        funext j; by_cases hj : j = q
        · subst hj; simp [eBit, hx, hy]
        · simp [eBit, hj, (hxy j hj).symm]
      rw [ite_eq_left heq]; simp [matX, hx, hy]
    · have hne : y ≠ x + eBit q := by
        intro h; have := congrFun h q; simp [eBit, hx, hy] at this
      rw [ite_eq_right hne]; simp [matX, hx, hy]
  · rw [ite_eq_right hxy]
    have hne : y ≠ x + eBit q := by
      intro h; apply hxy; intro j hj
      have := congrFun h j; simp [eBit, hj] at this; exact this.symm
    rw [ite_eq_right hne]

private lemma gate_Z_eq_pauli {n : ℕ} (q : Fin n) :
    (Gate.Z q).mat = pauliOp 0 (eBit q) := by
  ext x y
  simp only [Gate.mat, onQubit, pauliOp, Matrix.of_apply, add_zero, bitDot_eBit_left]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl]
    rcases fin2_cases (x q) with h | h <;> simp [matZ, signBit, h]
  · rw [ite_eq_right (Ne.symm hxy)]
    by_cases hall : ∀ j, j ≠ q → x j = y j
    · rw [ite_eq_left hall]
      have hqne : x q ≠ y q := by
        intro hq; apply hxy; funext j; by_cases hj : j = q
        · subst hj; exact hq
        · exact hall j hj
      rcases fin2_cases (x q) with hx | hx <;> rcases fin2_cases (y q) with hy | hy
      · exact absurd (hx.trans hy.symm) hqne
      · simp [matZ, hx, hy]
      · simp [matZ, hx, hy]
      · exact absurd (hx.trans hy.symm) hqne
    · rw [ite_eq_right hall]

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
    rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl]
    rcases fin2_cases (x q) with h | h <;> simp [h]
  · rw [ite_eq_right hxy]
    by_cases hall : ∀ j, j ≠ q → x j = y j
    · rw [ite_eq_left hall]
      have hqne : x q ≠ y q := by
        intro hq; apply hxy; funext j; by_cases hj : j = q
        · subst hj; exact hq
        · exact hall j hj
      rcases fin2_cases (x q) with hx | hx <;> rcases fin2_cases (y q) with hy | hy
      · exact absurd (hx.trans hy.symm) hqne
      · simp [hx, hy]
      · simp [hx, hy]
      · exact absurd (hx.trans hy.symm) hqne
    · rw [ite_eq_right hall]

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
    · rw [ite_eq_left h, ite_eq_left h]
      have hx : (x + a) q = x q := by simp [ha0]
      rw [hx]
      rcases fin2_cases (x q) with hq | hq <;> simp [hq]
    · rw [ite_eq_right h, ite_eq_right h]
  · refine ⟨-Complex.I, a, b + eBit q, ?_⟩
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, pauliOp]
    by_cases h : y = x + a
    · rw [ite_eq_left h, ite_eq_left h, bitDot_add_left, bitDot_eBit_left, signBit_add]
      rcases fin2_cases (x q) with hq | hq
      · have hxa : (x + a) q = 1 := by simp [hq, ha1]
        simp [hq, hxa, signBit]
      · have hxa : (x + a) q = 0 := by simp [hq, ha1]
        by_cases hbx : bitDot b x = 0 <;> simp [hq, hxa, signBit, hbx]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]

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
    · rw [ite_eq_left h, ite_eq_left h]
      have hx : (x + a) q = x q := by simp [ha0]
      rw [hx]
      rcases fin2_cases (x q) with hq | hq <;> simp [hq]
    · rw [ite_eq_right h, ite_eq_right h]
  · refine ⟨Complex.I, a, b + eBit q, ?_⟩
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, pauliOp]
    by_cases h : y = x + a
    · rw [ite_eq_left h, ite_eq_left h, bitDot_add_left, bitDot_eBit_left, signBit_add]
      rcases fin2_cases (x q) with hq | hq
      · have hxa : (x + a) q = 1 := by simp [hq, ha1]
        simp [hq, hxa, signBit]
      · have hxa : (x + a) q = 0 := by simp [hq, ha1]
        by_cases hbx : bitDot b x = 0 <;> simp [hq, hxa, signBit, hbx]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]

private lemma cz_mat_eq {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    (Gate.CZ c t).mat = Matrix.diagonal (fun x : Bits n => signBit (x c * x t)) := by
  ext x y
  simp only [Gate.mat, controlled, Matrix.of_apply, Matrix.diagonal, hct, ite_false]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl]
    rcases fin2_cases (x c) with hc | hc <;> rcases fin2_cases (x t) with ht | ht <;>
      simp [hc, ht, matZ, signBit]
  · rw [ite_eq_right hxy]
    by_cases hxc : x c = 0
    · rw [ite_eq_left hxc, ite_eq_right hxy]
    · rw [ite_eq_right hxc]
      by_cases hall : ∀ j, j ≠ t → x j = y j
      · rw [ite_eq_left hall]
        have htne : x t ≠ y t := by
          intro ht; apply hxy; funext j; by_cases hj : j = t
          · subst hj; exact ht
          · exact hall j hj
        rcases fin2_cases (x t) with hx | hx <;> rcases fin2_cases (y t) with hy | hy
        · exact absurd (hx.trans hy.symm) htne
        · simp [matZ, hx, hy, hxy]
        · simp [matZ, hx, hy, hxy]
        · exact absurd (hx.trans hy.symm) htne
      · rw [ite_eq_right hall]; simp [hxy]

private lemma conj_CZ {n : ℕ} (c t : Fin n) (a b : Bits n) :
    IsScaledPauli ((Gate.CZ c t).mat * pauliOp a b * Matrix.conjTranspose (Gate.CZ c t).mat) := by
  by_cases hct : c = t
  · subst hct
    have h1 : (Gate.CZ c c).mat = 1 := by ext x y; simp [Gate.mat, controlled, Matrix.one_apply]
    refine ⟨1, a, b, ?_⟩; simp [h1]
  · rw [cz_mat_eq hct, diag_conj_pauli]
    let b' : Bits n := b + (fun j => if j = c then a t else 0) + (fun j => if j = t then a c else 0)
    refine ⟨signBit (a c * a t), a, b', ?_⟩
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, pauliOp]
    by_cases h : y = x + a
    · rw [ite_eq_left h, ite_eq_left h]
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
          simp [xc, xt, ac, at']
      rw [hexp]; simp only [signBit_add]; ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]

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
  · subst hj; simp only [ite_true, ite_eq_right hct]
    rw [add_assoc, fin2_add_self, add_zero]
  · simp [hj]

private lemma cnot_mat_eq {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    (Gate.CNOT c t).mat = Matrix.of fun x y : Bits n => if y = cnotLin c t x then 1 else 0 := by
  ext x y
  simp only [Gate.mat, controlled, Matrix.of_apply, hct, ite_false]
  by_cases hxc : x c = 0
  · rw [ite_eq_left hxc]
    have hLx : cnotLin c t x = x := by
      funext j; simp only [cnotLin]
      split_ifs with h
      · subst h; simp [hxc]
      · rfl
    rw [hLx]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [ite_eq_right hxc]
    have hxc1 : x c = 1 := (fin2_cases (x c)).resolve_left hxc
    by_cases hall : ∀ j, j ≠ t → x j = y j
    · rw [ite_eq_left hall]
      rcases fin2_cases (x t) with hx | hx <;> rcases fin2_cases (y t) with hy | hy
      · have hne : y ≠ cnotLin c t x := by
          intro h; have := congrFun h t; simp [cnotLin, hxc1, hx, hy] at this
        rw [ite_eq_right hne]; simp [matX, hx, hy]
      · have heq : y = cnotLin c t x := by
          funext j; simp only [cnotLin]; by_cases hj : j = t
          · subst hj; simp [hxc1, hx, hy]
          · simp [hj, (hall j hj).symm]
        rw [ite_eq_left heq]; simp [matX, hx, hy]
      · have heq : y = cnotLin c t x := by
          funext j; simp only [cnotLin]; by_cases hj : j = t
          · subst hj; simp [hxc1, hx, hy]
          · simp [hj, (hall j hj).symm]
        rw [ite_eq_left heq]; simp [matX, hx, hy]
      · have hne : y ≠ cnotLin c t x := by
          intro h; have := congrFun h t; simp [cnotLin, hxc1, hx, hy] at this
        rw [ite_eq_right hne]; simp [matX, hx, hy]
    · rw [ite_eq_right hall]
      have hne : y ≠ cnotLin c t x := by
        intro h; apply hall; intro j hj
        have := congrFun h j; simp [cnotLin, hj] at this; exact this.symm
      rw [ite_eq_right hne]

private lemma cnot_conjTranspose {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    Matrix.conjTranspose (Gate.CNOT c t).mat = (Gate.CNOT c t).mat := by
  rw [cnot_mat_eq hct]; ext x y; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : x = cnotLin c t y ↔ y = cnotLin c t x := by
    constructor
    · intro h; rw [h, cnotLin_invol hct]
    · intro h; rw [h, cnotLin_invol hct]
  by_cases h : y = cnotLin c t x
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; simp
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]; simp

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
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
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
      rw [ite_eq_left h0x, ite_eq_left h1x]
      by_cases hall : ∀ j, j ≠ q → x j + a j = z j
      · rw [ite_eq_left hall]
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
          rw [ite_eq_left hz0, ite_eq_right hz1, hza]; simp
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
          rw [ite_eq_right hz0, ite_eq_left hz1, hza]; simp
      · rw [ite_eq_right hall]
        have hz0 : z ≠ Function.update x q 0 + a := by
          intro h; apply hall; intro j hj; have := congrFun h j; simp [Function.update_of_ne hj] at this; exact this.symm
        have hz1 : z ≠ Function.update x q 1 + a := by
          intro h; apply hall; intro j hj; have := congrFun h j; simp [Function.update_of_ne hj] at this; exact this.symm
        rw [ite_eq_right hz0, ite_eq_right hz1]; simp
    · intro w hw
      have hxw : ¬ ∀ j, j ≠ q → x j = w j := fun h => hw fun j hj => (h j hj).symm
      simp only [Gate.mat, onQubit, Matrix.of_apply]; rw [ite_eq_right hxw, zero_mul]
  simp only [hstep1]
  rw [sum_bits_eq_update q y]
  · have h0y : ∀ j, j ≠ q → Function.update y q 0 j = y j := fun j hj => Function.update_of_ne hj _ _
    have h1y : ∀ j, j ≠ q → Function.update y q 1 j = y j := fun j hj => Function.update_of_ne hj _ _
    simp only [Gate.mat, onQubit, Matrix.of_apply, Function.update_self,
      Matrix.smul_apply, smul_eq_mul, pauliOp]
    rw [ite_eq_left h0y, ite_eq_left h1y]
    by_cases hall : ∀ j, j ≠ q → x j + a j = y j
    · have hall0 : ∀ j, j ≠ q → x j + a j = Function.update y q 0 j := by
        intro j hj; rw [Function.update_of_ne hj]; exact hall j hj
      have hall1 : ∀ j, j ≠ q → x j + a j = Function.update y q 1 j := by
        intro j hj; rw [Function.update_of_ne hj]; exact hall j hj
      rw [ite_eq_left hall0, ite_eq_left hall1]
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
        simp only [ha, hb, hx, hy, zero_add, add_zero, fin2_one_add_one, mul_zero,
          mul_one, one_mul, signBit_zero, signBit_one, matH_00, matH_01, matH_10, matH_11,
          hne01, hne10, ↓reduceIte]
        field_simp [hsne]
        first | ring1 | (ring_nf; simp only [hs2])
    · have hall0 : ¬ ∀ j, j ≠ q → x j + a j = Function.update y q 0 j := by
        intro h; apply hall; intro j hj; have := h j hj; rwa [Function.update_of_ne hj] at this
      have hall1 : ¬ ∀ j, j ≠ q → x j + a j = Function.update y q 1 j := by
        intro h; apply hall; intro j hj; have := h j hj; rwa [Function.update_of_ne hj] at this
      have hyne : y ≠ x + a' := by
        intro h; apply hall; intro j hj
        have := congrFun h j; simp [a', Function.update_of_ne hj] at this; exact this.symm
      rw [ite_eq_right hall0, ite_eq_right hall1, ite_eq_right hyne]; simp
  · intro z hz
    simp only [Gate.mat, onQubit, Matrix.of_apply]
    rw [ite_eq_right hz, mul_zero]

private lemma conj_clifford_gate {n : ℕ} (g : Gate n) (hg : g.isT = false)
    {M : Op n} (hM : IsScaledPauli M) :
    IsScaledPauli (g.mat * M * Matrix.conjTranspose g.mat) := by
  rcases hM with ⟨c, a, b, rfl⟩
  have hpull : g.mat * (c • pauliOp a b) * Matrix.conjTranspose g.mat =
      c • (g.mat * pauliOp a b * Matrix.conjTranspose g.mat) := by
    simp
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
      simp [matS, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  | Sdg q =>
    apply onQubit_unitary
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matSdg, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  | X q =>
    apply onQubit_unitary
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  | Z q =>
    apply onQubit_unitary
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  | CZ c t =>
    by_cases hct : c = t
    · subst hct
      have h1 : (Gate.CZ c c).mat = 1 := by ext x y; simp [Gate.mat, controlled, Matrix.one_apply]
      rw [h1]; simp
    · rw [cz_mat_eq hct]
      apply diag_unitary
      intro x
      unfold signBit
      split_ifs <;> simp
  | CNOT c t =>
    by_cases hct : c = t
    · subst hct
      have h1 : (Gate.CNOT c c).mat = 1 := by ext x y; simp [Gate.mat, controlled, Matrix.one_apply]
      rw [h1]; simp
    · rw [cnot_conjTranspose hct, cnot_mat_eq hct]
      ext x y
      rw [Matrix.mul_apply, Finset.sum_eq_single (cnotLin c t x)]
      · simp only [Matrix.of_apply, ite_true, one_mul, Matrix.one_apply, cnotLin_invol hct]
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy, Ne.symm hxy]
      · intro z _ hz
        simp only [Matrix.of_apply, ite_eq_right hz, zero_mul]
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

-- The CCZ state differs from the uniform superposition at just one string.
private def phase (x : Bits 3) : ℂ := if x = 1 then -1 else 1

private noncomputable def scale : ℂ := 1 / (Real.sqrt 2 : ℂ) ^ 3

private noncomputable def psi : Amp 3 := ccz.mulVec (fun _ => scale)

private lemma scale_ne : scale ≠ 0 := div_ne_zero one_ne_zero (pow_ne_zero _ sqrt2_ne_zero)

private lemma amp (x : Bits 3) : psi x = phase x * scale :=
  Matrix.mulVec_diagonal phase (fun _ => scale) x

private lemma pauli_apply (a b : Bits 3) (v : Amp 3) (x : Bits 3) :
    (pauliOp a b).mulVec v x = signBit (bitDot b x) * v (x+a) := by
  simp [Matrix.mulVec, dotProduct, pauliOp, ite_mul]

-- For a nonzero shift a, the phase ratio is negative exactly at 1 and 1-a.
-- After translating by 1 and dividing by its value there, a Pauli character
-- would thus be negative at every point outside {0,-a}. Choose u,v with
-- u,v,u+v all outside this set.
private lemma avoid (a : Bits 3) :
    ∃ u v : Bits 3, (u ≠ 0 ∧ u+a ≠ 0) ∧ (v ≠ 0 ∧ v+a ≠ 0) ∧
      (u+v ≠ 0 ∧ (u+v)+a ≠ 0) := by
  have card : (Finset.univ : Finset (Bits 3)).card = 8 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rfl
  have pair : ({0,-a} : Finset (Bits 3)).card ≤ 2 := by
    simpa using Finset.card_insert_le 0 ({-a} : Finset (Bits 3))
  obtain ⟨u,_,hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt pair (show 2 < (Finset.univ : Finset (Bits 3)).card by rw [card]; decide))
  let s : Finset (Bits 3) := {0,-a}
  have four : (insert (-u) (insert (-(u+a)) s)).card < Finset.univ.card (α := Bits 3) := by
    have h₁ := Finset.card_insert_le (-u) (insert (-(u+a)) s)
    have h₂ := Finset.card_insert_le (-(u+a)) s
    have h₃ : s.card ≤ 2 := pair
    omega
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card four
  simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hu hv
  refine ⟨u,v,⟨hu.1, fun h => hu.2 (eq_neg_of_add_eq_zero_left h)⟩,
    ⟨hv.2.2.1, fun h => hv.2.2.2 (eq_neg_of_add_eq_zero_left h)⟩,
    fun h => hv.1 (eq_neg_of_add_eq_zero_right h), ?_⟩
  intro h
  apply hv.2.1
  apply eq_neg_of_add_eq_zero_right
  rw [add_right_comm, h]

private lemma trivial_symmetry {M : Op 3} (hM : IsScaledPauli M) (fix : M.mulVec psi = psi) :
    M = 1 := by
  obtain ⟨c,a,b,rfl⟩ := hM
  have ratio (x : Bits 3) : c * signBit (bitDot b x) * phase (x+a) = phase x := by
    have h := congrFun fix x
    rw [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,pauli_apply,amp,amp] at h
    apply mul_right_cancel₀ scale_ne
    simpa only [mul_assoc] using h
  by_cases ha : a = 0
  · subst a
    have unit (x : Bits 3) : c * signBit (bitDot b x) = 1 := by
      have h := ratio x
      rw [add_zero] at h
      apply mul_right_cancel₀ (show phase x ≠ 0 by unfold phase; split <;> norm_num)
      rw [h,one_mul]
    ext x y
    by_cases h : x = y
    · subst y
      simp [pauliOp,unit]
    · simp [pauliOp,h,Ne.symm h]
  · have ref : c * signBit (bitDot b 1) = -1 := by
      simpa [phase,ha] using ratio 1
    have neg (x : Bits 3) (hx : x ≠ 0 ∧ x+a ≠ 0) : signBit (bitDot b x) = -1 := by
      have h := ratio (1+x)
      rw [add_assoc,bitDot_add_right,signBit_add,← mul_assoc,ref] at h
      simpa [phase,hx.1,hx.2,neg_eq_iff_eq_neg] using h
    obtain ⟨u,v,hu,hv,huv⟩ := avoid a
    have h := neg _ huv
    rw [bitDot_add_right,signBit_add,neg u hu,neg v hv] at h
    norm_num at h

-- A scaled Clifford output has a nonidentity Pauli symmetry, obtained
-- by conjugating Z on the first input qubit through the Clifford circuit.
private lemma no_one : ¬ StabRankLE psi 1 := by
  rintro ⟨d,u,hu,he⟩
  rw [Fintype.sum_unique] at he
  obtain ⟨C,hC,hout⟩ := hu default
  rw [hout,Circuit.out] at he
  let Z : Op 3 := pauliOp 0 (eBit 0)
  have hz : Z.mulVec (ket0 3) = ket0 3 := by
    funext x
    rw [show Z = pauliOp 0 (eBit 0) from rfl,pauli_apply,add_zero]
    by_cases h : x = 0
    · simp [h,bitDot_zero_right,signBit_zero]
    · simp [ket0,h]
  have inv : Matrix.conjTranspose C.mat * C.mat = 1 :=
    mul_eq_one_comm.mp (clifford_circuit_unitary C hC)
  have hp : IsScaledPauli Z := ⟨1, 0, eBit 0, (one_smul ℂ Z).symm⟩
  have fix : (C.mat * Z * Matrix.conjTranspose C.mat).mulVec psi = psi := by
    rw [he, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc _ _ C.mat,
      inv, mul_one, ← Matrix.mulVec_mulVec, hz]
  have ident := trivial_symmetry (conj_clifford_circuit C hC hp) fix
  have zz : Z = 1 := by
    have h := congrArg (fun A => Matrix.conjTranspose C.mat * A * C.mat) ident
    simpa only [← Matrix.mul_assoc,inv,one_mul,mul_one,Matrix.mul_assoc Z] using h
  have h := congrArg (fun A : Op 3 => A 1 1) zz
  norm_num [Z,pauliOp,bitDot_eBit_left,signBit,Matrix.one_apply] at h

private lemma no_zero : ¬ StabRankLE psi 0 := by
  rintro ⟨d,u,_,he⟩
  have h := congrFun he 1
  simp [amp, phase, scale_ne] at h

-- A wire action has just two input terms in every row.
private lemma wire (q : Fin 3) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Amp 3) (x : Bits 3) :
    (onQubit q A).mulVec v x =
    A (x q) 0 * v (Function.update x q 0) + A (x q) 1 * v (Function.update x q 1) := by
  rw [Matrix.mulVec,dotProduct,sum_bits_eq_update q x]
  · have h (b : Fin 2) : ∀ j, j ≠ q → x j = Function.update x q b j :=
      fun j hj => (Function.update_of_ne hj _ _).symm
    simp only [onQubit,Matrix.of_apply,Function.update_self,ite_eq_left (h 0),ite_eq_left (h 1)]
  · intro z hz
    have h : ¬ ∀ j, j ≠ q → x j = z j := fun e => hz (fun j hj => (e j hj).symm)
    simp [onQubit,h]

private lemma zero_iff (x : Bits 3) : x = 0 ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨h0,h1,h2⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

private lemma plus : IsStabilizerState (fun _ : Bits 3 => scale) := by
  refine ⟨[.H 0,.H 1,.H 2], by simp [Circuit.IsClifford, Gate.isT], ?_⟩
  have h (i : Fin 2) : matH i 0 = 1 / (Real.sqrt 2 : ℂ) := by fin_cases i <;> rfl
  funext x
  simp only [Circuit.out,Circuit.mat,List.foldl_cons,List.foldl_nil,mul_one,
    ← Matrix.mulVec_mulVec,Gate.mat,wire,ket0,zero_iff]
  norm_num [Function.update,h, scale]
  ring

private lemma ones : IsStabilizerState (ket (1 : Bits 3)) := by
  refine ⟨[.X 0,.X 1,.X 2], by simp [Circuit.IsClifford, Gate.isT], ?_⟩
  have h : eBit (2 : Fin 3) + eBit 1 + eBit 0 = 1 := by
    funext i; fin_cases i <;> rfl
  funext x
  simp only [Circuit.out,Circuit.mat,List.foldl_cons,List.foldl_nil,mul_one,
    ← Matrix.mulVec_mulVec,gate_X_eq_pauli,pauli_apply,bitDot_zero_left,signBit_zero,one_mul]
  rw [add_assoc x, add_assoc x, h]
  have hx : x+1 = 0 ↔ x = 1 := by
    rw [add_eq_zero_iff_eq_neg, show -(1 : Bits 3) = 1 from
      neg_eq_of_add_eq_zero_right (funext fun _ => fin2_one_add_one)]
  simp [ket0,ket,hx]

private lemma upper : StabRankLE psi 2 := by
  refine ⟨![1,-2*scale], ![(fun _ : Bits 3 => scale),ket (1 : Bits 3)], ?_, ?_⟩
  · exact Fin.forall_fin_two.mpr ⟨plus,ones⟩
  · rw [Fin.sum_univ_two]
    change psi = (1 : ℂ) • (fun _ : Bits 3 => scale) + (-2*scale) • ket (1 : Bits 3)
    funext x
    by_cases h : x = 1 <;> simp [amp,phase,ket,h]
    ring

end PEqualBQP.Outside.L_sim_32

open PEqualBQP PEqualBQP.Outside.L_sim_32

theorem PEqualBQP.Outside.L_sim_32 :
    PEqualBQP.stabilizerRank (Matrix.mulVec PEqualBQP.ccz
      (fun _ : PEqualBQP.Bits 3 => 1 / (Real.sqrt 2 : ℂ) ^ 3)) = 2 := by
  let ranks : Set ℕ := {k | StabRankLE psi k}
  have ht : 2 ∈ ranks := upper
  have best : StabRankLE psi (sInf ranks) := Nat.sInf_mem ⟨2,ht⟩
  change sInf ranks = 2
  apply Nat.le_antisymm (Nat.sInf_le ht)
  by_contra! h
  rcases (show sInf ranks = 0 ∨ sInf ranks = 1 by omega) with hz | ho
  · rw [hz] at best
    exact no_zero best
  · rw [ho] at best
    exact no_one best
