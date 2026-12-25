import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.Perm.Sign
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_deq_13

open PEqualBQP

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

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
  left_inv p := by rfl
  right_inv x := by funext j; fin_cases j <;> rfl

private def splitQubit1 : (Fin 2 × (Fin 2 × Fin 2)) ≃ Bits 3 where
  toFun p := ![p.2.1, p.1, p.2.2]
  invFun x := (x 1, x 0, x 2)
  left_inv p := by rfl
  right_inv x := by funext j; fin_cases j <;> rfl

private def splitQubit2 : (Fin 2 × (Fin 2 × Fin 2)) ≃ Bits 3 where
  toFun p := ![p.2.1, p.2.2, p.1]
  invFun x := (x 2, x 0, x 1)
  left_inv p := by rfl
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
      have h1 := h 1 (by decide)
      have h2 := h 2 (by decide)
      exact Prod.ext h1 h2
    · rintro ⟨⟩ j hj
      fin_cases j
      · exact absurd rfl hj
      · rfl
      · rfl
  · apply hhelper splitQubit1 (fun _ => rfl)
    intro ⟨a, u1, u2⟩ ⟨b, v1, v2⟩
    constructor
    · intro h
      have h0 := h 0 (by decide)
      have h2 := h 2 (by decide)
      exact Prod.ext h0 h2
    · rintro ⟨⟩ j hj
      fin_cases j
      · rfl
      · exact absurd rfl hj
      · rfl
  · apply hhelper splitQubit2 (fun _ => rfl)
    intro ⟨a, u1, u2⟩ ⟨b, v1, v2⟩
    constructor
    · intro h
      have h0 := h 0 (by decide)
      have h1 := h 1 (by decide)
      exact Prod.ext h0 h1
    · rintro ⟨⟩ j hj
      fin_cases j
      · rfl
      · rfl
      · exact absurd rfl hj

private lemma det_matH : Matrix.det matH = -1 := by
  rw [Matrix.det_fin_two]
  simp only [matH, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := sqrt2_sq
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h; rw [h] at hs; norm_num at hs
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
    have h1 := congrArg (Int.cast (R := ℂ)) (hprod c t hct)
    simpa [Int.cast_prod] using h1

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

end PEqualBQP.Outside.L_deq_13

theorem PEqualBQP.Outside.L_deq_13 :
    ∀ C : PEqualBQP.Circuit 3,
      PEqualBQP.Circuit.mat C = PEqualBQP.ccz →
      PEqualBQP.Circuit.tCount C % 2 = 1 := by
  intro C hC
  have h1 : Matrix.det C.mat = (-1 : ℂ) ^ C.tCount :=
    PEqualBQP.Outside.L_deq_13.circuit_det C
  rw [hC, PEqualBQP.Outside.L_deq_13.det_ccz] at h1
  by_contra hne
  have heven : C.tCount % 2 = 0 := by omega
  have hdiv : 2 ∣ C.tCount := Nat.dvd_of_mod_eq_zero heven
  rcases hdiv with ⟨k, hk⟩
  rw [hk, pow_mul] at h1
  norm_num at h1
