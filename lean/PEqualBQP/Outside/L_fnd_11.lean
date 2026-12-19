import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_11

open PEqualBQP

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

private lemma cz_apply {n : ℕ} (c t : Fin n) (hct : c ≠ t) (x y : Bits n) :
    controlled c t matZ x y =
      if x = y then (if x c = 1 ∧ x t = 1 then -1 else 1) else 0 := by
  by_cases hxy : x = y
  · subst hxy
    rcases fin2_cases (x c) with h1 | h1 <;> rcases fin2_cases (x t) with h2 | h2 <;>
      simp [controlled, hct, matZ, h1, h2]
  · simp only [controlled, Matrix.of_apply, hct, hxy, if_false]
    by_cases hc : x c = 0
    · simp [hc]
    · simp only [hc, if_false]
      by_cases hall : ∀ j, j ≠ t → x j = y j
      · have hne : x t ≠ y t := by
          intro h
          apply hxy
          funext j
          by_cases hj : j = t
          · subst hj; exact h
          · exact hall j hj
        rw [if_pos hall]
        rcases fin2_cases (x t) with h2 | h2 <;> rcases fin2_cases (y t) with h3 | h3 <;>
          simp_all [matZ]
      · rw [if_neg hall]

end PEqualBQP.Outside.L_fnd_11

theorem PEqualBQP.Outside.L_fnd_11 :
    ∀ (n : ℕ) (c t : Fin n), (PEqualBQP.Gate.CZ c t).mat = (PEqualBQP.Gate.CZ t c).mat := by
  intro n c t
  by_cases hct : c = t
  · subst hct; rfl
  · ext x y
    show PEqualBQP.controlled c t PEqualBQP.matZ x y = PEqualBQP.controlled t c PEqualBQP.matZ x y
    rw [PEqualBQP.Outside.L_fnd_11.cz_apply c t hct, PEqualBQP.Outside.L_fnd_11.cz_apply t c (Ne.symm hct)]
    by_cases hxy : x = y
    · simp only [hxy, if_true, and_comm]
    · simp only [hxy, if_false]
