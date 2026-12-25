import Mathlib.Tactic.FinCases
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_12

open PEqualBQP

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private def flipBit {n : ℕ} (q : Fin n) (x : Bits n) : Bits n :=
  Function.update x q (1 - x q)

private def cnotMap {n : ℕ} (c t : Fin n) (x : Bits n) : Bits n :=
  if x c = 0 then x else flipBit t x

private def permMat {n : ℕ} (f : Bits n → Bits n) : Op n :=
  Matrix.of fun x y => if y = f x then 1 else 0

private lemma permMat_mul {n : ℕ} (f g : Bits n → Bits n) :
    permMat f * permMat g = permMat (fun x => g (f x)) := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro z _ hzf
    simp [hzf]
  · intro h; exact absurd (Finset.mem_univ (f x)) h

private lemma onQubit_matX_eq_permMat {n : ℕ} (q : Fin n) :
    onQubit q matX = permMat (flipBit q) := by
  ext x y
  simp only [onQubit, permMat, Matrix.of_apply, flipBit]
  by_cases hxy : ∀ j, j ≠ q → x j = y j
  · rw [if_pos hxy]
    rcases fin2_cases (x q) with hx0 | hx1 <;> rcases fin2_cases (y q) with hy0 | hy1
    · have hne : y ≠ Function.update x q 1 := by
        intro h; have := congrFun h q; simp [hy0] at this
      simp [matX, hx0, hy0, hne]
    · have heq : y = Function.update x q 1 := by
        funext j; by_cases hj : j = q
        · subst hj; simp [hy1]
        · rw [Function.update_of_ne hj]; exact (hxy j hj).symm
      simp [matX, hx0, hy1, heq]
    · have heq : y = Function.update x q 0 := by
        funext j; by_cases hj : j = q
        · subst hj; simp [hy0]
        · rw [Function.update_of_ne hj]; exact (hxy j hj).symm
      simp [matX, hx1, hy0, heq]
    · have hne : y ≠ Function.update x q 0 := by
        intro h; have := congrFun h q; simp [hy1] at this
      simp [matX, hx1, hy1, hne]
  · rw [if_neg hxy]
    have hne : y ≠ Function.update x q (1 - x q) := by
      intro h; apply hxy; intro j hj
      have := congrFun h j
      rw [Function.update_of_ne hj] at this
      exact this.symm
    simp [hne]

private lemma controlled_matX_eq_permMat {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    controlled c t matX = permMat (cnotMap c t) := by
  ext x y
  simp only [controlled, permMat, cnotMap, Matrix.of_apply, hct, ite_false]
  by_cases hxc : x c = 0
  · simp only [hxc, ite_true]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp [hxy, hyx]
  · simp only [hxc, ite_false]
    have h := congrFun (congrFun (onQubit_matX_eq_permMat t) x) y
    simpa only [onQubit, permMat, Matrix.of_apply] using h

private lemma flipBit_comm {n : ℕ} {c t : Fin n} (hct : c ≠ t) (x : Bits n) :
    flipBit c (flipBit t x) = flipBit t (flipBit c x) := by
  funext j
  simp only [flipBit]
  by_cases hjc : j = c
  · subst hjc
    simp [Function.update_of_ne hct]
  · by_cases hjt : j = t
    · subst hjt
      simp [Function.update_of_ne (Ne.symm hct)]
    · simp [Function.update_of_ne hjc, Function.update_of_ne hjt]

private lemma cnot_conj_flip_eq {n : ℕ} {c t : Fin n} (hct : c ≠ t) (x : Bits n) :
    cnotMap c t (flipBit c (cnotMap c t x)) = flipBit t (flipBit c x) := by
  rcases fin2_cases (x c) with hx0 | hx1
  · have h1 : cnotMap c t x = x := by simp [cnotMap, hx0]
    rw [h1]
    have h2 : flipBit c x c = 1 := by simp [flipBit, hx0]
    simp [cnotMap, h2]
  · have h1 : cnotMap c t x = flipBit t x := by simp [cnotMap, hx1]
    rw [h1]
    have hftc : flipBit t x c = 1 := by
      simp [flipBit, Function.update_of_ne hct, hx1]
    have h2 : flipBit c (flipBit t x) c = 0 := by
      change Function.update (flipBit t x) c (1 - flipBit t x c) c = 0
      rw [Function.update_self, hftc]
      simp
    simp only [cnotMap, h2, ite_true]
    exact flipBit_comm hct x

end PEqualBQP.Outside.L_fnd_12

theorem PEqualBQP.Outside.L_fnd_12 :
    ∀ (n : ℕ) (c t : Fin n), c ≠ t →
      (PEqualBQP.Gate.CNOT c t).mat * (PEqualBQP.Gate.X c).mat *
        (PEqualBQP.Gate.CNOT c t).mat =
      (PEqualBQP.Gate.X c).mat * (PEqualBQP.Gate.X t).mat := by
  intro n c t hct
  change PEqualBQP.controlled c t PEqualBQP.matX *
      PEqualBQP.onQubit c PEqualBQP.matX *
      PEqualBQP.controlled c t PEqualBQP.matX =
    PEqualBQP.onQubit c PEqualBQP.matX * PEqualBQP.onQubit t PEqualBQP.matX
  rw [PEqualBQP.Outside.L_fnd_12.controlled_matX_eq_permMat c t hct,
    PEqualBQP.Outside.L_fnd_12.onQubit_matX_eq_permMat c,
    PEqualBQP.Outside.L_fnd_12.onQubit_matX_eq_permMat t,
    PEqualBQP.Outside.L_fnd_12.permMat_mul,
    PEqualBQP.Outside.L_fnd_12.permMat_mul,
    PEqualBQP.Outside.L_fnd_12.permMat_mul]
  congr 1
  funext x
  exact PEqualBQP.Outside.L_fnd_12.cnot_conj_flip_eq hct x
