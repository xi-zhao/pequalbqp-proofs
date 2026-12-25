import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_10

open PEqualBQP

private lemma matX_mul_matX : matX * matX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matX, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sum_bits_eq_update {n : ℕ} (q : Fin n) (x : Bits n)
    (f : Bits n → ℂ)
    (hf : ∀ z, (¬ ∀ j, j ≠ q → z j = x j) → f z = 0) :
    ∑ z : Bits n, f z =
      f (Function.update x q 0) + f (Function.update x q 1) := by
  have hne : Function.update x q 0 ≠ Function.update x q 1 := by
    intro h
    have hq := congrFun h q
    simp at hq
  rw [← Finset.sum_subset (Finset.subset_univ
    ({Function.update x q 0, Function.update x q 1} : Finset (Bits n)))]
  · rw [Finset.sum_pair hne]
  · intro z _ hz
    apply hf
    intro hall
    apply hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    generalize hzq : z q = a
    fin_cases a
    · left
      funext j
      by_cases hj : j = q
      · subst hj; simpa using hzq
      · rw [Function.update_of_ne hj]; exact hall j hj
    · right
      funext j
      by_cases hj : j = q
      · subst hj; simpa using hzq
      · rw [Function.update_of_ne hj]; exact hall j hj

private lemma controlled_one {n : ℕ} (c t : Fin n) :
    controlled c t (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext x y
  simp only [controlled, Matrix.of_apply, Matrix.one_apply]
  by_cases hct : c = t
  · simp [hct]
  · simp only [hct, ite_false]
    by_cases hxc : x c = 0
    · simp [hxc]
    · simp only [hxc, ite_false]
      by_cases hxy : ∀ j, j ≠ t → x j = y j
      · rw [if_pos hxy]
        by_cases hxt : x t = y t
        · have hEq : x = y := by
            funext j
            by_cases hj : j = t
            · subst hj; exact hxt
            · exact hxy j hj
          simp [hxt, hEq]
        · have hNe : x ≠ y := fun h => hxt (congrFun h t)
          simp [hxt, hNe]
      · have hNe : x ≠ y := fun h => hxy (fun j _ => by rw [h])
        rw [if_neg hxy, if_neg hNe]

private lemma controlled_mul {n : ℕ} (c t : Fin n) (hct : c ≠ t)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    controlled c t A * controlled c t B = controlled c t (A * B) := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases hxc : x c = 0
  · simp only [controlled, Matrix.of_apply, hct, ite_false, hxc, ite_true]
    rw [Finset.sum_eq_single x]
    · simp [hxc]
    · intro z _ hzx
      have hxz : x ≠ z := Ne.symm hzx
      simp [hxz]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · by_cases hxy : ∀ j, j ≠ t → x j = y j
    · rw [sum_bits_eq_update t x]
      · have h0x : ∀ j, j ≠ t → x j = Function.update x t 0 j :=
          fun j hj => (Function.update_of_ne hj _ _).symm
        have h1x : ∀ j, j ≠ t → x j = Function.update x t 1 j :=
          fun j hj => (Function.update_of_ne hj _ _).symm
        have h0y : ∀ j, j ≠ t → Function.update x t 0 j = y j := by
          intro j hj; rw [Function.update_of_ne hj]; exact hxy j hj
        have h1y : ∀ j, j ≠ t → Function.update x t 1 j = y j := by
          intro j hj; rw [Function.update_of_ne hj]; exact hxy j hj
        have h0c : Function.update x t 0 c ≠ 0 := by
          rw [Function.update_of_ne hct]; exact hxc
        have h1c : Function.update x t 1 c ≠ 0 := by
          rw [Function.update_of_ne hct]; exact hxc
        simp only [controlled, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Function.update_self, hct, ite_false, hxc, h0c, h1c,
          if_pos hxy, if_pos h0x, if_pos h1x, if_pos h0y, if_pos h1y]
      · intro z hz
        have hxz : ¬ ∀ j, j ≠ t → x j = z j :=
          fun h => hz fun j hj => (h j hj).symm
        simp only [controlled, Matrix.of_apply, hct, ite_false, hxc, hxz, zero_mul]
    · simp only [controlled, Matrix.of_apply, hct, ite_false, hxc, hxy]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hxz : ∀ j, j ≠ t → x j = z j
      · have hzc : z c ≠ 0 := by rw [← hxz c hct]; exact hxc
        have hzy : ¬ ∀ j, j ≠ t → z j = y j :=
          fun h => hxy fun j hj => (hxz j hj).trans (h j hj)
        simp [hzc, hzy]
      · simp [hxz]

end PEqualBQP.Outside.L_fnd_10

theorem PEqualBQP.Outside.L_fnd_10 :
    ∀ (n : ℕ) (c t : Fin n),
      (PEqualBQP.Gate.CNOT c t).mat * (PEqualBQP.Gate.CNOT c t).mat = 1 := by
  intro n c t
  change PEqualBQP.controlled c t PEqualBQP.matX * PEqualBQP.controlled c t PEqualBQP.matX = 1
  by_cases hct : c = t
  · subst hct
    have h1 : PEqualBQP.controlled c c PEqualBQP.matX = 1 := by
      ext x y
      simp [PEqualBQP.controlled, Matrix.one_apply]
    rw [h1, mul_one]
  · rw [PEqualBQP.Outside.L_fnd_10.controlled_mul c t hct,
      PEqualBQP.Outside.L_fnd_10.matX_mul_matX,
      PEqualBQP.Outside.L_fnd_10.controlled_one]
