import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_16

open PEqualBQP

private lemma onQubit_mul_entry {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (x y : Bits n) :
    (onQubit p A * onQubit q B) x y =
      if ∀ j, j ≠ p → j ≠ q → x j = y j then A (x p) (y p) * B (x q) (y q) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hxy : ∀ j, j ≠ p → j ≠ q → x j = y j
  · rw [ite_eq_left hxy]
    rw [Finset.sum_eq_single (Function.update x p (y p))]
    · have h1 : ∀ j, j ≠ p → x j = Function.update x p (y p) j :=
        fun j hj => (Function.update_of_ne hj (y p) x).symm
      have h2 : ∀ j, j ≠ q → Function.update x p (y p) j = y j := by
        intro j hjq
        by_cases hjp : j = p
        · subst hjp
          simp
        · rw [Function.update_of_ne hjp]
          exact hxy j hjp hjq
      simp only [onQubit, Matrix.of_apply, ite_eq_left h1, ite_eq_left h2,
        Function.update_self, Function.update_of_ne hpq.symm]
    · intro z _ hz
      simp only [onQubit, Matrix.of_apply]
      by_cases h1 : ∀ j, j ≠ p → x j = z j
      · by_cases h2 : ∀ j, j ≠ q → z j = y j
        · exfalso
          apply hz
          funext j
          by_cases hjp : j = p
          · subst hjp
            rw [Function.update_self]
            exact h2 j hpq
          · rw [Function.update_of_ne hjp]
            exact (h1 j hjp).symm
        · simp [h2]
      · simp [h1]
    · intro h
      exact absurd (Finset.mem_univ (Function.update x p (y p))) h
  · rw [ite_eq_right hxy]
    apply Finset.sum_eq_zero
    intro z _
    simp only [onQubit, Matrix.of_apply]
    by_cases h1 : ∀ j, j ≠ p → x j = z j
    · by_cases h2 : ∀ j, j ≠ q → z j = y j
      · exfalso
        apply hxy
        intro j hjp hjq
        exact (h1 j hjp).trans (h2 j hjq)
      · simp [h2]
    · simp [h1]

end PEqualBQP.Outside.L_fnd_16

theorem PEqualBQP.Outside.L_fnd_16 :
    ∀ (n : ℕ) (p q : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ),
      p ≠ q →
      PEqualBQP.onQubit p A * PEqualBQP.onQubit q B =
        PEqualBQP.onQubit q B * PEqualBQP.onQubit p A := by
  intro n p q A B hpq
  ext x y
  rw [PEqualBQP.Outside.L_fnd_16.onQubit_mul_entry hpq A B x y,
    PEqualBQP.Outside.L_fnd_16.onQubit_mul_entry hpq.symm B A x y]
  by_cases h : ∀ j, j ≠ p → j ≠ q → x j = y j
  · have h' : ∀ j, j ≠ q → j ≠ p → x j = y j := fun j hq hp => h j hp hq
    rw [ite_eq_left h, ite_eq_left h', mul_comm]
  · have h' : ¬ ∀ j, j ≠ q → j ≠ p → x j = y j :=
      fun h0 => h fun j hp hq => h0 j hq hp
    rw [ite_eq_right h, ite_eq_right h']
