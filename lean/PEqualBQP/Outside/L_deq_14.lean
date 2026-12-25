import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.Perm.Sign
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_deq_14

open PEqualBQP

/-! ## Basic Fin 2 / Bits / sqrt 2 helpers -/

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma fin2_one_add_one : (1 : Fin 2) + 1 = 0 := rfl

private lemma fin2_add_self (a : Fin 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma bits_add_self {n : ℕ} (a : Bits n) : a + a = 0 := by
  funext j; exact fin2_add_self (a j)

private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma sqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h; have hs := sqrt2_sq; rw [h] at hs; norm_num at hs

private lemma matH_00 : matH 0 0 = 1 / (Real.sqrt 2 : ℂ) := rfl
private lemma matH_01 : matH 0 1 = 1 / (Real.sqrt 2 : ℂ) := rfl
private lemma matH_10 : matH 1 0 = 1 / (Real.sqrt 2 : ℂ) := rfl
private lemma matH_11 : matH 1 1 = -1 / (Real.sqrt 2 : ℂ) := rfl

/-! ## Part 1: Determinant parity (from L-deq-13) -/

private lemma omega_pow_four : omega ^ 4 = -1 := by
  have h2 : omega ^ 2 = Complex.I := by
    unfold omega
    rw [div_pow, sqrt2_sq]
    have h1 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
      ring_nf
      simp [Complex.I_sq]
    rw [h1]
    ring
  calc omega ^ 4 = (omega ^ 2) ^ 2 := by ring
    _ = Complex.I ^ 2 := by rw [h2]
    _ = -1 := Complex.I_sq

private lemma star_omega_pow_four : (star omega) ^ 4 = -1 := by
  calc (star omega) ^ 4 = star (omega ^ 4) := by rw [star_pow]
    _ = star (-1 : ℂ) := by rw [omega_pow_four]
    _ = -1 := by simp

private def splitQubit0 : (Fin 2 × (Fin 2 × Fin 2)) ≃ Bits 3 where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv _ := rfl
  right_inv x := by funext j; fin_cases j <;> rfl

private def splitQubit1 : (Fin 2 × (Fin 2 × Fin 2)) ≃ Bits 3 where
  toFun p := ![p.2.1, p.1, p.2.2]
  invFun x := (x 1, x 0, x 2)
  left_inv _ := rfl
  right_inv x := by funext j; fin_cases j <;> rfl

private def splitQubit2 : (Fin 2 × (Fin 2 × Fin 2)) ≃ Bits 3 where
  toFun p := ![p.2.1, p.2.2, p.1]
  invFun x := (x 2, x 0, x 1)
  left_inv _ := rfl
  right_inv x := by funext j; fin_cases j <;> rfl

private lemma det_onQubit_three (q : Fin 3) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.det (onQubit q A) = (Matrix.det A) ^ 4 := by
  have hhelper : ∀ (e : (Fin 2 × (Fin 2 × Fin 2)) ≃ Bits 3),
      (∀ p, e p q = p.1) →
      (∀ p₁ p₂, (∀ j : Fin 3, j ≠ q → e p₁ j = e p₂ j) ↔ p₁.2 = p₂.2) →
      Matrix.det (onQubit q A) = (Matrix.det A) ^ 4 := by
    intro e he1 he2
    rw [← Matrix.det_submatrix_equiv_self e (onQubit q A)]
    have hblock : (onQubit q A).submatrix e e =
        Matrix.blockDiagonal (fun (_ : Fin 2 × Fin 2) => A) := by
      ext ⟨a, u⟩ ⟨b, v⟩
      simp only [Matrix.submatrix_apply, onQubit, Matrix.of_apply, Matrix.blockDiagonal_apply, he1]
      by_cases huv : u = v
      · have hall := (he2 (a, u) (b, v)).mpr huv
        rw [if_pos hall, if_pos huv]
      · have hnot : ¬ ∀ j : Fin 3, j ≠ q → e (a, u) j = e (b, v) j :=
          fun h => huv ((he2 (a, u) (b, v)).mp h)
        rw [if_neg hnot, if_neg huv]
    rw [hblock, Matrix.det_blockDiagonal]
    simp
  fin_cases q
  · apply hhelper splitQubit0 (fun _ => rfl)
    intro ⟨a, u1, u2⟩ ⟨b, v1, v2⟩
    constructor
    · intro h
      exact Prod.ext (h 1 (by decide)) (h 2 (by decide))
    · rintro ⟨⟩ j hj
      fin_cases j
      · exact absurd rfl hj
      · rfl
      · rfl
  · apply hhelper splitQubit1 (fun _ => rfl)
    intro ⟨a, u1, u2⟩ ⟨b, v1, v2⟩
    constructor
    · intro h
      exact Prod.ext (h 0 (by decide)) (h 2 (by decide))
    · rintro ⟨⟩ j hj
      fin_cases j
      · rfl
      · exact absurd rfl hj
      · rfl
  · apply hhelper splitQubit2 (fun _ => rfl)
    intro ⟨a, u1, u2⟩ ⟨b, v1, v2⟩
    constructor
    · intro h
      exact Prod.ext (h 0 (by decide)) (h 1 (by decide))
    · rintro ⟨⟩ j hj
      fin_cases j
      · rfl
      · rfl
      · exact absurd rfl hj

private lemma det_matH : Matrix.det matH = -1 := by
  rw [Matrix.det_fin_two]
  simp only [matH_00, matH_01, matH_10, matH_11]
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := sqrt2_sq
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt2_ne_zero
  field_simp [hne]
  rw [hs]
  ring

private def cnotPerm (c t : Fin 3) (hct : c ≠ t) : Equiv.Perm (Bits 3) where
  toFun x := if x c = 0 then x else Function.update x t (1 - x t)
  invFun x := if x c = 0 then x else Function.update x t (1 - x t)
  left_inv x := by
    by_cases hxc : x c = 0
    · simp [hxc]
    · simp only [hxc, ite_false]
      have huc : Function.update x t (1 - x t) c = x c := Function.update_of_ne hct _ _
      rw [huc, if_neg hxc]
      funext j
      by_cases hj : j = t
      · subst hj; simp only [Function.update_self]
        rcases fin2_cases (x j) with h | h <;> simp [h]
      · simp [Function.update_of_ne hj]
  right_inv x := by
    by_cases hxc : x c = 0
    · simp [hxc]
    · simp only [hxc, ite_false]
      have huc : Function.update x t (1 - x t) c = x c := Function.update_of_ne hct _ _
      rw [huc, if_neg hxc]
      funext j
      by_cases hj : j = t
      · subst hj; simp only [Function.update_self]
        rcases fin2_cases (x j) with h | h <;> simp [h]
      · simp [Function.update_of_ne hj]

private lemma controlled_matX_eq_perm (c t : Fin 3) (hct : c ≠ t) :
    controlled c t matX = (1 : Op 3).submatrix (cnotPerm c t hct) id := by
  ext x y
  simp only [controlled, Matrix.of_apply, hct, ite_false, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, cnotPerm, Equiv.coe_fn_mk]
  by_cases hxc : x c = 0
  · simp [hxc]
  · simp only [hxc, ite_false]
    by_cases hall : ∀ j, j ≠ t → x j = y j
    · rw [if_pos hall]
      rcases fin2_cases (x t) with hx | hx <;> rcases fin2_cases (y t) with hy | hy
      · have hne : Function.update x t 1 ≠ y := by
          intro h; have := congrFun h t; simp [hy] at this
        simp [matX, hx, hy, hne]
      · have heq : Function.update x t 1 = y := by
          funext j; by_cases hj : j = t
          · subst hj; simp [hy]
          · rw [Function.update_of_ne hj]; exact hall j hj
        simp [matX, hx, hy, heq]
      · have heq : Function.update x t 0 = y := by
          funext j; by_cases hj : j = t
          · subst hj; simp [hy]
          · rw [Function.update_of_ne hj]; exact hall j hj
        simp [matX, hx, hy, heq]
      · have hne : Function.update x t 0 ≠ y := by
          intro h; have := congrFun h t; simp [hy] at this
        simp [matX, hx, hy, hne]
    · rw [if_neg hall]
      have hne : Function.update x t (1 - x t) ≠ y := by
        intro h; apply hall; intro j hj
        have := congrFun h j; rwa [Function.update_of_ne hj] at this
      simp [hne]

private lemma sign_cnotPerm (c t : Fin 3) (hct : c ≠ t) :
    Equiv.Perm.sign (cnotPerm c t hct) = 1 := by
  have hk_ex : ∃ k : Fin 3, k ≠ c ∧ k ≠ t := by
    fin_cases c <;> fin_cases t
    all_goals first | exact absurd rfl hct | exact ⟨2, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨0, by decide, by decide⟩
  rcases hk_ex with ⟨k, hkc, hkt⟩
  let a0 : Bits 3 := fun j => if j = c then 1 else 0
  let a1 : Bits 3 := fun j => if j = c ∨ j = t then 1 else 0
  let b0 : Bits 3 := fun j => if j = c ∨ j = k then 1 else 0
  let b1 : Bits 3 := fun _ => 1
  have ha : a0 ≠ a1 := by
    intro h; have := congrFun h t; simp [a0, a1, Ne.symm hct] at this
  have hb : b0 ≠ b1 := by
    intro h; have := congrFun h t; simp [b0, b1, Ne.symm hct, Ne.symm hkt] at this
  have hperm : cnotPerm c t hct = Equiv.swap a0 a1 * Equiv.swap b0 b1 := by
    ext x j
    have hall3 : ∀ i : Fin 3, i = c ∨ i = t ∨ i = k := by
      intro i; fin_cases c <;> fin_cases t <;> fin_cases k <;> fin_cases i <;>
        first | exact absurd rfl hct | exact absurd rfl hkc | exact absurd rfl hkt | simp
    have hcases : x = a0 ∨ x = a1 ∨ x = b0 ∨ x = b1 ∨ x c = 0 := by
      rcases fin2_cases (x c) with hc | hc
      · exact Or.inr (Or.inr (Or.inr (Or.inr hc)))
      · rcases fin2_cases (x t) with ht | ht <;> rcases fin2_cases (x k) with hk' | hk'
        · left; funext i; rcases hall3 i with rfl | rfl | rfl <;>
            simp [a0, hc, ht, hk', Ne.symm hct, hkc]
        · right; right; left; funext i; rcases hall3 i with rfl | rfl | rfl <;>
            simp [b0, hc, ht, hk', Ne.symm hct, Ne.symm hkt]
        · right; left; funext i; rcases hall3 i with rfl | rfl | rfl <;>
            simp [a1, hc, ht, hk', hkc, hkt]
        · right; right; right; left; funext i; rcases hall3 i with rfl | rfl | rfl <;>
            simp [b1, hc, ht, hk']
    have hab00 : a0 ≠ b0 := by intro h; have := congrFun h k; simp [a0, b0, hkc] at this
    have hab01 : a0 ≠ b1 := by intro h; have := congrFun h k; simp [a0, b1, hkc] at this
    have hab10 : a1 ≠ b0 := by intro h; have := congrFun h k; simp [a1, b0, hkc, hkt] at this
    have hab11 : a1 ≠ b1 := by intro h; have := congrFun h k; simp [a1, b1, hkc, hkt] at this
    rcases hcases with rfl | rfl | rfl | rfl | hc0
    · simp only [cnotPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hab00 hab01, Equiv.swap_apply_left]
      simp only [a0, a1, ite_true, (by decide : (1 : Fin 2) ≠ 0), ite_false]
      by_cases hjt : j = t
      · subst hjt; simp [Ne.symm hct]
      · simp [Function.update_of_ne hjt, hjt]
    · simp only [cnotPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hab10 hab11, Equiv.swap_apply_right]
      simp only [a0, a1, true_or, ite_true, (by decide : (1 : Fin 2) ≠ 0), ite_false]
      by_cases hjt : j = t
      · subst hjt; simp [Ne.symm hct]
      · simp [Function.update_of_ne hjt, hjt]
    · simp only [cnotPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab01.symm hab11.symm]
      simp only [b0, b1, true_or, ite_true, (by decide : (1 : Fin 2) ≠ 0), ite_false]
      by_cases hjt : j = t
      · subst hjt; simp [Ne.symm hct, Ne.symm hkt]
      · rcases hall3 j with rfl | rfl | rfl
        · simp [Function.update_of_ne hct]
        · exact absurd rfl hjt
        · simp [Function.update_of_ne hkt]
    · simp only [cnotPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab00.symm hab10.symm]
      simp only [b0, b1, ite_true, (by decide : (1 : Fin 2) ≠ 0), ite_false]
      by_cases hjt : j = t
      · subst hjt; simp [Ne.symm hct, Ne.symm hkt]
      · rcases hall3 j with rfl | rfl | rfl
        · simp [Function.update_of_ne hct]
        · exact absurd rfl hjt
        · simp [Function.update_of_ne hkt]
    · have hxa0 : x ≠ a0 := by intro h; have := congrFun h c; simp [a0, hc0] at this
      have hxa1 : x ≠ a1 := by intro h; have := congrFun h c; simp [a1, hc0] at this
      have hxb0 : x ≠ b0 := by intro h; have := congrFun h c; simp [b0, hc0] at this
      have hxb1 : x ≠ b1 := by intro h; have := congrFun h c; simp [b1, hc0] at this
      simp only [cnotPerm, Equiv.coe_fn_mk, hc0, ite_true, Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hxb0 hxb1, Equiv.swap_apply_of_ne_of_ne hxa0 hxa1]
  rw [hperm, map_mul, Equiv.Perm.sign_swap ha, Equiv.Perm.sign_swap hb]
  simp

private lemma det_cnot_three (c t : Fin 3) : Matrix.det (controlled c t matX) = 1 := by
  by_cases hct : c = t
  · subst hct
    have h1 : controlled c c matX = 1 := by
      ext x y; simp [controlled, Matrix.one_apply]
    rw [h1, Matrix.det_one]
  · rw [controlled_matX_eq_perm c t hct, Matrix.det_permute, Matrix.det_one,
      sign_cnotPerm c t hct]
    simp

private lemma det_cz_three (c t : Fin 3) : Matrix.det (controlled c t matZ) = 1 := by
  by_cases hct : c = t
  · subst hct
    have h1 : controlled c c matZ = 1 := by
      ext x y; simp [controlled, Matrix.one_apply]
    rw [h1, Matrix.det_one]
  · have hdiag : controlled c t matZ =
        Matrix.diagonal (fun x : Bits 3 => if x c = 1 ∧ x t = 1 then (-1 : ℂ) else 1) := by
      ext x y
      simp only [controlled, Matrix.of_apply, Matrix.diagonal, hct, ite_false]
      by_cases hxy : x = y
      · subst hxy
        rw [if_pos rfl]
        rcases fin2_cases (x c) with hc | hc <;> rcases fin2_cases (x t) with ht | ht <;>
          simp [hc, ht, matZ]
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
    rw [hdiag, Matrix.det_diagonal]
    have hprod : ∀ (c' t' : Fin 3), c' ≠ t' →
        (∏ x : Bits 3, (if x c' = 1 ∧ x t' = 1 then (-1 : ℤ) else 1)) = 1 := by
      decide
    have hcast : (∏ x : Bits 3, (if x c = 1 ∧ x t = 1 then (-1 : ℂ) else 1)) =
        ((∏ x : Bits 3, (if x c = 1 ∧ x t = 1 then (-1 : ℤ) else 1) : ℤ) : ℂ) := by
      rw [Int.cast_prod]
      congr 1; funext x; split_ifs <;> simp
    rw [hcast, hprod c t hct]
    simp

private lemma det_gate_three (g : Gate 3) :
    Matrix.det g.mat = if g.isT then -1 else 1 := by
  cases g with
  | H q =>
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ite_false, det_onQubit_three, det_matH]
    norm_num
  | S q =>
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ite_false, det_onQubit_three,
      Matrix.det_fin_two, matS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, one_mul]
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  | Sdg q =>
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ite_false, det_onQubit_three,
      Matrix.det_fin_two, matSdg, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, one_mul]
    calc (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  | T q =>
    simp only [Gate.mat, Gate.isT, ite_true, det_onQubit_three,
      Matrix.det_fin_two, matT, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, one_mul]
    exact omega_pow_four
  | Tdg q =>
    simp only [Gate.mat, Gate.isT, ite_true, det_onQubit_three,
      Matrix.det_fin_two, matTdg, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, one_mul]
    exact star_omega_pow_four
  | X q =>
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ite_false, det_onQubit_three,
      Matrix.det_fin_two, matX, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  | Z q =>
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ite_false, det_onQubit_three,
      Matrix.det_fin_two, matZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  | CNOT c t =>
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ite_false, det_cnot_three]
  | CZ c t =>
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ite_false, det_cz_three]

private lemma foldl_det (C : Circuit 3) (M : Op 3) :
    Matrix.det (C.foldl (fun U g => g.mat * U) M) =
      (-1 : ℂ) ^ C.tCount * Matrix.det M := by
  induction C generalizing M with
  | nil => simp [Circuit.tCount]
  | cons g C ih =>
    simp only [List.foldl_cons, Circuit.tCount, List.countP_cons]
    rw [ih (g.mat * M), Matrix.det_mul, det_gate_three g]
    cases h : g.isT <;> simp [Circuit.tCount, pow_succ] <;> ring

private lemma circuit_det (C : Circuit 3) :
    Matrix.det C.mat = (-1 : ℂ) ^ C.tCount := by
  have h := foldl_det C 1
  simpa [Circuit.mat] using h

private lemma det_ccz : Matrix.det ccz = -1 := by
  unfold ccz
  rw [Matrix.det_diagonal]
  rw [Finset.prod_eq_single (fun _ : Fin 3 => (1 : Fin 2))]
  · simp
  · intro x _ hne
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma tCount_mod_two (C : Circuit 3) (hC : Circuit.mat C = ccz) :
    Circuit.tCount C % 2 = 1 := by
  have h1 : Matrix.det C.mat = (-1 : ℂ) ^ C.tCount := circuit_det C
  rw [hC, det_ccz] at h1
  by_contra hne
  have heven : C.tCount % 2 = 0 := by omega
  have hdiv : 2 ∣ C.tCount := Nat.dvd_of_mod_eq_zero heven
  rcases hdiv with ⟨k, hk⟩
  rw [hk, pow_mul] at h1
  norm_num at h1

/-! ## Part 2: Pauli group & Clifford conjugation -/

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

private lemma bitDot_eBit_right {n : ℕ} (x : Bits n) (q : Fin n) :
    bitDot x (eBit q) = x q := by
  rw [bitDot_comm, bitDot_eBit_left]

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

private lemma circuit_mat_append {n : ℕ} (C₁ C₂ : Circuit n) :
    Circuit.mat (C₁ ++ C₂) = Circuit.mat C₂ * Circuit.mat C₁ := by
  simp only [Circuit.mat, List.foldl_append]
  exact foldl_mul_right C₂ (Circuit.mat C₁)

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

/-! ## Part 3: Ruling out tCount = 1 via Pauli inner products -/

private lemma split_tCount_one {n : ℕ} (C : Circuit n) (h : Circuit.tCount C = 1) :
    ∃ (A B : Circuit n) (g : Gate n),
      A.IsClifford ∧ B.IsClifford ∧ g.isT = true ∧ C = A ++ [g] ++ B := by
  induction C with
  | nil => simp [Circuit.tCount] at h
  | cons x xs ih =>
    simp only [Circuit.tCount, List.countP_cons] at h
    cases hx : x.isT
    · simp [hx] at h
      rcases ih h with ⟨A, B, g, hA, hB, hg, rfl⟩
      refine ⟨x :: A, B, g, ?_, hB, hg, rfl⟩
      intro g' hg'
      simp only [List.mem_cons] at hg'
      rcases hg' with rfl | hmem
      · exact hx
      · exact hA g' hmem
    · simp [hx] at h
      exact ⟨[], xs, x, fun _ hm => by simp at hm, h, hx, rfl⟩

private lemma gate_T_decomp {n : ℕ} (g : Gate n) (hg : g.isT = true) :
    ∃ (q : Fin n) (α β : ℂ), g.mat = α • (1 : Op n) + β • (Gate.Z q).mat := by
  cases g with
  | T q =>
    refine ⟨q, (1 + omega) / 2, (1 - omega) / 2, ?_⟩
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
  | Tdg q =>
    refine ⟨q, (1 + star omega) / 2, (1 - star omega) / 2, ?_⟩
    have hT : (Gate.Tdg q).mat = Matrix.diagonal (fun x : Bits n => if x q = 0 then 1 else star omega) :=
      onQubit_diag q 1 (star omega)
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
  | H _ | S _ | Sdg _ | X _ | Z _ | CNOT _ _ | CZ _ _ => simp [Gate.isT] at hg

private lemma gate_Z_conjTranspose {n : ℕ} (q : Fin n) :
    Matrix.conjTranspose (Gate.Z q).mat = (Gate.Z q).mat := by
  simp only [Gate.mat, onQubit_conjTranspose]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [matZ, Matrix.conjTranspose_apply]

private lemma conj_T_gate {n : ℕ} (g : Gate n) (hg : g.isT = true)
    {M : Op n} (hM : IsScaledPauli M) :
    ∃ (u v : ℂ) (a₁ b₁ a₂ b₂ : Bits n),
      g.mat * M * Matrix.conjTranspose g.mat = u • pauliOp a₁ b₁ + v • pauliOp a₂ b₂ := by
  rcases gate_T_decomp g hg with ⟨q, α, β, hmat⟩
  rcases hM with ⟨c, a, b, rfl⟩
  have hdag : Matrix.conjTranspose g.mat =
      star α • (1 : Op n) + star β • (Gate.Z q).mat := by
    rw [hmat, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, gate_Z_conjTranspose]
  rw [hdag, hmat, gate_Z_eq_pauli q]
  have h1 : pauliOp a b * pauliOp 0 (eBit q) =
      signBit (a q) • pauliOp a (b + eBit q) := by
    rw [pauliOp_mul, bitDot_eBit_left, add_zero]
  have h2 : pauliOp 0 (eBit q) * pauliOp a b = pauliOp a (b + eBit q) := by
    rw [pauliOp_mul, bitDot_zero_right, signBit_zero, one_smul, zero_add, add_comm (eBit q) b]
  have h3 : pauliOp a (b + eBit q) * pauliOp 0 (eBit q) =
      signBit (a q) • pauliOp a b := by
    rw [pauliOp_mul, bitDot_eBit_left, add_zero, add_assoc, bits_add_self, add_zero]
  refine ⟨α * c * star α + β * c * star β * signBit (a q),
    α * c * star β * signBit (a q) + β * c * star α, a, b, a, b + eBit q, ?_⟩
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_smul, h1, h2, h3]
  have hrhs :
      (α * c * star α + β * c * star β * signBit (a q)) • pauliOp a b +
      (α * c * star β * signBit (a q) + β * c * star α) • pauliOp a (b + eBit q) =
      (α * c * star α) • pauliOp a b +
      (β * c * star α) • pauliOp a (b + eBit q) +
      ((α * c * star β * signBit (a q)) • pauliOp a (b + eBit q) +
      (β * c * star β * signBit (a q)) • pauliOp a b) := by
    simp only [add_smul]; abel
  rw [hrhs]
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; ring
  · congr 1
    · congr 1; ring
    · congr 1; ring

private lemma conj_oneT_circuit {n : ℕ} (C : Circuit n) (hT : Circuit.tCount C = 1)
    (q₀ : Fin n) :
    ∃ (c₁ c₂ : ℂ) (a₁ b₁ a₂ b₂ : Bits n),
      Circuit.mat C * (Gate.X q₀).mat * Matrix.conjTranspose (Circuit.mat C) =
        c₁ • pauliOp a₁ b₁ + c₂ • pauliOp a₂ b₂ := by
  rcases split_tCount_one C hT with ⟨A, B, g, hA, hB, hg, rfl⟩
  have hmat : Circuit.mat (A ++ [g] ++ B) = Circuit.mat B * g.mat * Circuit.mat A := by
    rw [circuit_mat_append, circuit_mat_append]
    simp only [Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one, Matrix.mul_assoc]
  rw [hmat, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have hassoc :
      Circuit.mat B * g.mat * Circuit.mat A * (Gate.X q₀).mat *
        (Matrix.conjTranspose (Circuit.mat A) *
         (Matrix.conjTranspose g.mat * Matrix.conjTranspose (Circuit.mat B))) =
      Circuit.mat B *
        (g.mat * (Circuit.mat A * (Gate.X q₀).mat * Matrix.conjTranspose (Circuit.mat A)) *
         Matrix.conjTranspose g.mat) *
        Matrix.conjTranspose (Circuit.mat B) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc]
  have hX : IsScaledPauli (Gate.X q₀).mat :=
    ⟨1, eBit q₀, 0, by rw [one_smul, gate_X_eq_pauli]⟩
  have hAX := conj_clifford_circuit A hA hX
  rcases conj_T_gate g hg hAX with ⟨u, v, a₁, b₁, a₂, b₂, hmid⟩
  rw [hmid]
  have hB1 := conj_clifford_circuit B hB (⟨1, a₁, b₁, by rw [one_smul]⟩ : IsScaledPauli (pauliOp a₁ b₁))
  have hB2 := conj_clifford_circuit B hB (⟨1, a₂, b₂, by rw [one_smul]⟩ : IsScaledPauli (pauliOp a₂ b₂))
  rcases hB1 with ⟨d₁, a₁', b₁', hd₁⟩
  rcases hB2 with ⟨d₂, a₂', b₂', hd₂⟩
  refine ⟨u * d₁, v * d₂, a₁', b₁', a₂', b₂', ?_⟩
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hd₁, hd₂, smul_smul]

private def pauliInner {n : ℕ} (a b : Bits n) (M : Op n) : ℂ :=
  ∑ x : Bits n, signBit (bitDot b x) * M x (x + a)

private lemma pauliInner_add {n : ℕ} (a b : Bits n) (M₁ M₂ : Op n) :
    pauliInner a b (M₁ + M₂) = pauliInner a b M₁ + pauliInner a b M₂ := by
  unfold pauliInner
  rw [← Finset.sum_add_distrib]
  congr 1; funext x; simp [mul_add]

private lemma pauliInner_smul {n : ℕ} (a b : Bits n) (c : ℂ) (M : Op n) :
    pauliInner a b (c • M) = c * pauliInner a b M := by
  unfold pauliInner
  rw [Finset.mul_sum]
  congr 1; funext x; simp only [Matrix.smul_apply, smul_eq_mul]; ring

private lemma pauliInner_pauliOp_ne {n : ℕ} (a b a' b' : Bits n)
    (hne : (a, b) ≠ (a', b')) :
    pauliInner a b (pauliOp a' b') = 0 := by
  unfold pauliInner pauliOp
  by_cases ha : a = a'
  · subst ha
    have hb : b ≠ b' := fun h => hne (by rw [h])
    have hq_ex : ∃ q : Fin n, b q ≠ b' q := Function.ne_iff.mp hb
    rcases hq_ex with ⟨q, hq⟩
    have hbb' : (b + b') q = 1 := by
      simp only [Pi.add_apply]
      rcases fin2_cases (b q) with h1 | h1 <;> rcases fin2_cases (b' q) with h2 | h2
      · exact absurd (h1.trans h2.symm) hq
      · simp [h1, h2]
      · simp [h1, h2]
      · exact absurd (h1.trans h2.symm) hq
    have hS : (∑ x : Bits n, signBit (bitDot b x) *
        (Matrix.of fun x y => if y = x + a then signBit (bitDot b' x) else 0) x (x + a)) =
        ∑ x : Bits n, signBit (bitDot (b + b') x) := by
      apply Finset.sum_congr rfl; intro x _
      simp only [Matrix.of_apply, ite_true, bitDot_add_left, signBit_add]
    rw [hS]
    let e : Equiv.Perm (Bits n) :=
      { toFun := fun x => x + eBit q
        invFun := fun x => x + eBit q
        left_inv := fun x => by dsimp only; rw [add_assoc, bits_add_self, add_zero]
        right_inv := fun x => by dsimp only; rw [add_assoc, bits_add_self, add_zero] }
    set S : ℂ := ∑ x : Bits n, signBit (bitDot (b + b') x)
    have hneg : S = -S := by
      calc S = ∑ x : Bits n, signBit (bitDot (b + b') (e x)) :=
            (Equiv.sum_comp e (fun x => signBit (bitDot (b + b') x))).symm
        _ = ∑ x : Bits n, -signBit (bitDot (b + b') x) := by
            apply Finset.sum_congr rfl; intro x _
            change signBit (bitDot (b + b') (x + eBit q)) = _
            rw [bitDot_add_right, bitDot_eBit_right, hbb', signBit_add, signBit_one]
            ring
        _ = -S := Finset.sum_neg_distrib _
    have h2 : (2 : ℂ) * S = 0 := by
      calc (2 : ℂ) * S = S + S := by ring
        _ = S + (-S) := by nth_rw 2 [hneg]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · apply Finset.sum_eq_zero; intro x _
    have hxne : x + a ≠ x + a' := by
      intro h; apply ha
      have := congrArg (fun z => x + z) h
      simpa only [← add_assoc, bits_add_self, zero_add] using this
    simp [Matrix.of_apply, hxne]

private lemma pauliInner_ccz_X0 (b : Bits 3) :
    pauliInner (eBit (0 : Fin 3)) b (ccz * (Gate.X 0).mat * Matrix.conjTranspose ccz) =
      ((∑ x : Bits 3,
        (if bitDot b x = 0 then (1 : ℤ) else -1) *
        (if x 1 = 1 ∧ x 2 = 1 then (-1 : ℤ) else 1) : ℤ) : ℂ) := by
  have hccz : ccz = Matrix.diagonal (fun x : Bits 3 => if x = (fun _ => 1) then (-1 : ℂ) else 1) := rfl
  rw [hccz, gate_X_eq_pauli (0 : Fin 3), diag_conj_pauli]
  unfold pauliInner
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl; intro x _
  simp only [Matrix.of_apply, ite_true, bitDot_zero_left, signBit_zero, mul_one, signBit]
  have hsign :
      (if x = (fun _ : Fin 3 => (1 : Fin 2)) then (-1 : ℂ) else 1) *
      star (if x + eBit 0 = (fun _ : Fin 3 => (1 : Fin 2)) then (-1 : ℂ) else 1) =
      if x 1 = 1 ∧ x 2 = 1 then (-1 : ℂ) else 1 := by
    have h0 : (x + eBit (0 : Fin 3)) 0 = x 0 + 1 := by simp [eBit]
    have h1 : (x + eBit (0 : Fin 3)) 1 = x 1 := by simp [eBit]
    have h2 : (x + eBit (0 : Fin 3)) 2 = x 2 := by simp [eBit]
    have hx_eq : x = (fun _ : Fin 3 => (1 : Fin 2)) ↔ x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 := by
      constructor
      · intro h; subst h; simp
      · rintro ⟨c0, c1, c2⟩; funext j; fin_cases j <;> assumption
    have hx'_eq : x + eBit (0 : Fin 3) = (fun _ : Fin 3 => (1 : Fin 2)) ↔
        x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 1 := by
      constructor
      · intro h
        have c0 := congrFun h 0; have c1 := congrFun h 1; have c2 := congrFun h 2
        rw [h0] at c0; rw [h1] at c1; rw [h2] at c2
        refine ⟨?_, c1, c2⟩
        rcases fin2_cases (x 0) with hx0 | hx0
        · exact hx0
        · rw [hx0] at c0; exact absurd c0 (by decide)
      · rintro ⟨c0, c1, c2⟩
        funext j; fin_cases j
        · simp [eBit, c0]
        · simp [eBit, c1]
        · simp [eBit, c2]
    rcases fin2_cases (x 0) with hx0 | hx0 <;>
      rcases fin2_cases (x 1) with hx1 | hx1 <;>
      rcases fin2_cases (x 2) with hx2 | hx2 <;>
      simp [hx_eq, hx'_eq, hx0, hx1, hx2]
  rw [hsign]
  push_cast
  split_ifs <;> simp

private lemma sum_ccz_b0 :
    (∑ x : Bits 3,
      (if bitDot (![0, 0, 0] : Bits 3) x = 0 then (1 : ℤ) else -1) *
      (if x 1 = 1 ∧ x 2 = 1 then (-1 : ℤ) else 1)) = 4 := by
  decide

private lemma sum_ccz_b1 :
    (∑ x : Bits 3,
      (if bitDot (![0, 1, 0] : Bits 3) x = 0 then (1 : ℤ) else -1) *
      (if x 1 = 1 ∧ x 2 = 1 then (-1 : ℤ) else 1)) = 4 := by
  decide

private lemma sum_ccz_b2 :
    (∑ x : Bits 3,
      (if bitDot (![0, 0, 1] : Bits 3) x = 0 then (1 : ℤ) else -1) *
      (if x 1 = 1 ∧ x 2 = 1 then (-1 : ℤ) else 1)) = 4 := by
  decide

end PEqualBQP.Outside.L_deq_14

theorem PEqualBQP.Outside.L_deq_14 :
    ∀ C : PEqualBQP.Circuit 3,
      PEqualBQP.Circuit.mat C = PEqualBQP.ccz →
      3 ≤ PEqualBQP.Circuit.tCount C := by
  intro C hC
  have hodd : PEqualBQP.Circuit.tCount C % 2 = 1 :=
    PEqualBQP.Outside.L_deq_14.tCount_mod_two C hC
  by_contra hlt
  have hT1 : PEqualBQP.Circuit.tCount C = 1 := by omega
  rcases PEqualBQP.Outside.L_deq_14.conj_oneT_circuit C hT1 0 with
    ⟨c₁, c₂, a₁, b₁, a₂, b₂, hconj⟩
  rw [hC] at hconj
  let p0 : PEqualBQP.Bits 3 × PEqualBQP.Bits 3 :=
    (PEqualBQP.Outside.L_deq_14.eBit 0, ![0, 0, 0])
  let p1 : PEqualBQP.Bits 3 × PEqualBQP.Bits 3 :=
    (PEqualBQP.Outside.L_deq_14.eBit 0, ![0, 1, 0])
  let p2 : PEqualBQP.Bits 3 × PEqualBQP.Bits 3 :=
    (PEqualBQP.Outside.L_deq_14.eBit 0, ![0, 0, 1])
  have hne01 : p0 ≠ p1 := by
    intro h; have := congrFun (congrArg Prod.snd h) 1; simp [p0, p1] at this
  have hne02 : p0 ≠ p2 := by
    intro h; have := congrFun (congrArg Prod.snd h) 2; simp [p0, p2] at this
  have hne12 : p1 ≠ p2 := by
    intro h; have := congrFun (congrArg Prod.snd h) 1; simp [p1, p2] at this
  have hzero : ∀ p : PEqualBQP.Bits 3 × PEqualBQP.Bits 3,
      p ≠ (a₁, b₁) → p ≠ (a₂, b₂) →
      PEqualBQP.Outside.L_deq_14.pauliInner p.1 p.2
        (PEqualBQP.ccz * (PEqualBQP.Gate.X 0).mat * Matrix.conjTranspose PEqualBQP.ccz) = 0 := by
    intro ⟨a, b⟩ h1 h2
    rw [hconj, PEqualBQP.Outside.L_deq_14.pauliInner_add,
      PEqualBQP.Outside.L_deq_14.pauliInner_smul,
      PEqualBQP.Outside.L_deq_14.pauliInner_smul,
      PEqualBQP.Outside.L_deq_14.pauliInner_pauliOp_ne a b a₁ b₁ h1,
      PEqualBQP.Outside.L_deq_14.pauliInner_pauliOp_ne a b a₂ b₂ h2]
    ring
  have hv0 : PEqualBQP.Outside.L_deq_14.pauliInner p0.1 p0.2
      (PEqualBQP.ccz * (PEqualBQP.Gate.X 0).mat * Matrix.conjTranspose PEqualBQP.ccz) = 4 := by
    dsimp only [p0]
    rw [PEqualBQP.Outside.L_deq_14.pauliInner_ccz_X0, PEqualBQP.Outside.L_deq_14.sum_ccz_b0]
    norm_num
  have hv1 : PEqualBQP.Outside.L_deq_14.pauliInner p1.1 p1.2
      (PEqualBQP.ccz * (PEqualBQP.Gate.X 0).mat * Matrix.conjTranspose PEqualBQP.ccz) = 4 := by
    dsimp only [p1]
    rw [PEqualBQP.Outside.L_deq_14.pauliInner_ccz_X0, PEqualBQP.Outside.L_deq_14.sum_ccz_b1]
    norm_num
  have hv2 : PEqualBQP.Outside.L_deq_14.pauliInner p2.1 p2.2
      (PEqualBQP.ccz * (PEqualBQP.Gate.X 0).mat * Matrix.conjTranspose PEqualBQP.ccz) = 4 := by
    dsimp only [p2]
    rw [PEqualBQP.Outside.L_deq_14.pauliInner_ccz_X0, PEqualBQP.Outside.L_deq_14.sum_ccz_b2]
    norm_num
  by_cases h0a : p0 = (a₁, b₁)
  · by_cases h1b : p1 = (a₂, b₂)
    · have := hzero p2 (by rw [← h0a]; exact hne02.symm) (by rw [← h1b]; exact hne12.symm)
      rw [hv2] at this; norm_num at this
    · have := hzero p1 (by rw [← h0a]; exact hne01.symm) h1b
      rw [hv1] at this; norm_num at this
  · by_cases h0b : p0 = (a₂, b₂)
    · by_cases h1a : p1 = (a₁, b₁)
      · have := hzero p2 (by rw [← h1a]; exact hne12.symm) (by rw [← h0b]; exact hne02.symm)
        rw [hv2] at this; norm_num at this
      · have := hzero p1 h1a (by rw [← h0b]; exact hne01.symm)
        rw [hv1] at this; norm_num at this
    · have := hzero p0 h0a h0b
      rw [hv0] at this; norm_num at this
