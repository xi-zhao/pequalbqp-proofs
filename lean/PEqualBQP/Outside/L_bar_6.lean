import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_bar_6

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
        rw [ite_eq_right hct, ite_eq_right hc0, ite_eq_left hne, Function.update_self]
        rcases fin2_cases (x t) with ht | ht <;> rw [ht] <;> rfl
      rw [hf, hent, one_mul]
  · intro z hz
    rcases fin2_cases (x c) with hc | hc
    · have hz' : z ≠ x := by simpa [flipIf, hc] using hz
      simp [controlled, hct, hc, Ne.symm hz']
    · simp only [flipIf, hc, ite_true] at hz
      simp only [controlled, Matrix.of_apply, ite_eq_right hct, hc]
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
      split_ifs with h
      · have hzt : z t = x t := by
          rcases fin2_cases (x t) with ht | ht <;> rcases fin2_cases (z t) with hz' | hz' <;>
            simp_all <;>
          · exfalso
            apply hz
            funext j
            by_cases hj : j = t
            · subst hj
              simp [hz']
            · simp [hj, h j hj]
        rw [hzt]
        rcases fin2_cases (x t) with ht | ht <;> simp [ht, matX]
      · rfl

private lemma cnot_entry (c t : Fin 2) (hct : c ≠ t) (x y : Bits 2) :
    (Gate.CNOT c t).mat x y = if flipIf c t x = y then 1 else 0 := by
  have h := row_cnot c t hct (1 : Op 2) x y
  simpa [Gate.mat, Matrix.one_apply] using h

private def b10 : Bits 2 := ![1, 0]
private def b11 : Bits 2 := ![1, 1]

private lemma lhs_val :
    ((Gate.CNOT (0 : Fin 2) (1 : Fin 2)).mat * (Gate.CNOT (1 : Fin 2) (0 : Fin 2)).mat) b10 b11 = 0 := by
  change (controlled (0 : Fin 2) (1 : Fin 2) matX * (Gate.CNOT (1 : Fin 2) (0 : Fin 2)).mat) b10 b11 = 0
  rw [row_cnot (0 : Fin 2) (1 : Fin 2) (by decide)]
  rw [cnot_entry (1 : Fin 2) (0 : Fin 2) (by decide)]
  have hne : flipIf (1 : Fin 2) (0 : Fin 2) (flipIf (0 : Fin 2) (1 : Fin 2) b10) ≠ b11 := by
    intro h
    have h0 := congrFun h 0
    simp [flipIf, b10, b11] at h0
  rw [ite_eq_right hne]

private lemma rhs_val :
    ((Gate.CNOT (1 : Fin 2) (0 : Fin 2)).mat * (Gate.CNOT (0 : Fin 2) (1 : Fin 2)).mat) b10 b11 = 1 := by
  change (controlled (1 : Fin 2) (0 : Fin 2) matX * (Gate.CNOT (0 : Fin 2) (1 : Fin 2)).mat) b10 b11 = 1
  rw [row_cnot (1 : Fin 2) (0 : Fin 2) (by decide)]
  rw [cnot_entry (0 : Fin 2) (1 : Fin 2) (by decide)]
  have heq : flipIf (0 : Fin 2) (1 : Fin 2) (flipIf (1 : Fin 2) (0 : Fin 2) b10) = b11 := by
    funext i
    fin_cases i <;> simp [flipIf, b10, b11]
  rw [ite_eq_left heq]

end PEqualBQP.Outside.L_bar_6

theorem PEqualBQP.Outside.L_bar_6 :
    ¬ ((PEqualBQP.Gate.CNOT (0 : Fin 2) (1 : Fin 2)).mat *
         (PEqualBQP.Gate.CNOT (1 : Fin 2) (0 : Fin 2)).mat =
       (PEqualBQP.Gate.CNOT (1 : Fin 2) (0 : Fin 2)).mat *
         (PEqualBQP.Gate.CNOT (0 : Fin 2) (1 : Fin 2)).mat) := by
  intro h
  have hent := congrFun (congrFun h PEqualBQP.Outside.L_bar_6.b10) PEqualBQP.Outside.L_bar_6.b11
  rw [PEqualBQP.Outside.L_bar_6.lhs_val, PEqualBQP.Outside.L_bar_6.rhs_val] at hent
  norm_num at hent
