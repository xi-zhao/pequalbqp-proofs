import Mathlib.Tactic.FinCases
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_18

open PEqualBQP

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private def flipBit {n : ℕ} (q : Fin n) (x : Bits n) : Bits n :=
  Function.update x q (1 - x q)

private def cnotMap {n : ℕ} (c t : Fin n) (x : Bits n) : Bits n :=
  if x c = 0 then x else flipBit t x

private def permMat {n : ℕ} (f : Bits n → Bits n) : Op n :=
  Matrix.of fun x y => if y = f x then 1 else 0

private lemma onQubit_matX_eq_permMat {n : ℕ} (q : Fin n) :
    onQubit q matX = permMat (flipBit q) := by
  ext x y
  simp only [onQubit, permMat, Matrix.of_apply, flipBit]
  by_cases hxy : ∀ j, j ≠ q → x j = y j
  · rw [ite_eq_left hxy]
    rcases fin2_cases (x q) with hx0 | hx1 <;> rcases fin2_cases (y q) with hy0 | hy1
    · have hne : y ≠ Function.update x q 1 := by
        intro h; have := congrFun h q; simp [hy0] at this
      simp [matX, hx0, hy0, hne]
    · have heq : y = Function.update x q 1 := by
        funext j; by_cases hj : j = q
        · subst hj; simp [hy1]
        · rw [Function.update_of_ne hj]; exact (hxy j hj).symm
      simp [matX, hx0, heq]
    · have heq : y = Function.update x q 0 := by
        funext j; by_cases hj : j = q
        · subst hj; simp [hy0]
        · rw [Function.update_of_ne hj]; exact (hxy j hj).symm
      simp [matX, hx1, heq]
    · have hne : y ≠ Function.update x q 0 := by
        intro h; have := congrFun h q; simp [hy1] at this
      simp [matX, hx1, hy1, hne]
  · rw [ite_eq_right hxy]
    have hne : y ≠ Function.update x q (1 - x q) := by
      intro h; apply hxy; intro j hj
      have := congrFun h j
      rw [Function.update_of_ne hj] at this
      exact this.symm
    simp [hne]

private lemma controlled_matX_eq_permMat {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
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

private lemma cnotMap_involutive {n : ℕ} {c t : Fin n} (hct : c ≠ t) (x : Bits n) :
    cnotMap c t (cnotMap c t x) = x := by
  rcases fin2_cases (x c) with hc0 | hc1
  · simp [cnotMap, hc0]
  · have h1 : cnotMap c t x = flipBit t x := by simp [cnotMap, hc1]
    rw [h1]
    have hfc : flipBit t x c = 1 := by
      simp [flipBit, Function.update_of_ne hct, hc1]
    simp only [cnotMap, hfc, one_ne_zero, ite_false]
    funext j
    simp only [flipBit]
    by_cases hjt : j = t
    · subst hjt
      simp only [Function.update_self]
      rcases fin2_cases (x j) with ht | ht <;> simp [ht]
    · simp [Function.update_of_ne hjt]

private lemma onQubit_matZ_eq_diagonal {n : ℕ} (q : Fin n) :
    onQubit q matZ = Matrix.diagonal (fun x : Bits n => if x q = 0 then (1 : ℂ) else -1) := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.diagonal]
  by_cases hxy : x = y
  · subst hxy
    have hself : ∀ j, j ≠ q → x j = x j := fun _ _ => rfl
    rw [ite_eq_left hself, ite_eq_left rfl]
    rcases fin2_cases (x q) with h | h <;> simp [matZ, h]
  · rw [ite_eq_right hxy]
    by_cases hrest : ∀ j, j ≠ q → x j = y j
    · rw [ite_eq_left hrest]
      have hneq : x q ≠ y q := by
        intro hq
        apply hxy
        funext j
        by_cases hj : j = q
        · subst hj; exact hq
        · exact hrest j hj
      rcases fin2_cases (x q) with hx0 | hx1 <;> rcases fin2_cases (y q) with hy0 | hy1
      · exact absurd (hx0.trans hy0.symm) hneq
      · simp [matZ, hx0, hy1]
      · simp [matZ, hx1, hy0]
      · exact absurd (hx1.trans hy1.symm) hneq
    · rw [ite_eq_right hrest]

private lemma permMat_mul_diagonal_mul_permMat {n : ℕ} (f : Bits n → Bits n)
    (hinv : ∀ x, f (f x) = x) (d : Bits n → ℂ) :
    permMat f * (Matrix.diagonal d * permMat f) = Matrix.diagonal (fun x => d (f x)) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
  · rw [Matrix.diagonal_mul]
    simp only [permMat, Matrix.of_apply, ite_true, one_mul, Matrix.diagonal]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, ite_eq_left (hinv x).symm, mul_one]
    · have hne : y ≠ f (f x) := fun hy => hxy (by rw [hy, hinv])
      rw [ite_eq_right hxy, ite_eq_right hne, mul_zero]
  · intro z _ hzf
    simp only [permMat, Matrix.of_apply, ite_eq_right hzf, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (f x)) h

private lemma phase_kickback_diag {n : ℕ} (c t : Fin n) (x : Bits n) :
    (if cnotMap c t x t = 0 then (1 : ℂ) else -1) =
      (if x t = 0 then (1 : ℂ) else -1) * (if x c = 0 then (1 : ℂ) else -1) := by
  rcases fin2_cases (x c) with hc | hc <;> rcases fin2_cases (x t) with ht | ht <;>
    simp [cnotMap, flipBit, hc, ht]

end PEqualBQP.Outside.L_fnd_18

theorem PEqualBQP.Outside.L_fnd_18 :
    ∀ (n : ℕ) (c t : Fin n), c ≠ t →
      PEqualBQP.Circuit.mat
        [PEqualBQP.Gate.CNOT c t, PEqualBQP.Gate.Z t, PEqualBQP.Gate.CNOT c t] =
      PEqualBQP.Circuit.mat
        [PEqualBQP.Gate.Z c, PEqualBQP.Gate.Z t] := by
  intro n c t hct
  change PEqualBQP.controlled c t PEqualBQP.matX *
      (PEqualBQP.onQubit t PEqualBQP.matZ *
        (PEqualBQP.controlled c t PEqualBQP.matX * 1)) =
    PEqualBQP.onQubit t PEqualBQP.matZ * (PEqualBQP.onQubit c PEqualBQP.matZ * 1)
  rw [mul_one, mul_one,
    PEqualBQP.Outside.L_fnd_18.controlled_matX_eq_permMat hct,
    PEqualBQP.Outside.L_fnd_18.onQubit_matZ_eq_diagonal t,
    PEqualBQP.Outside.L_fnd_18.onQubit_matZ_eq_diagonal c,
    PEqualBQP.Outside.L_fnd_18.permMat_mul_diagonal_mul_permMat
      (PEqualBQP.Outside.L_fnd_18.cnotMap c t)
      (PEqualBQP.Outside.L_fnd_18.cnotMap_involutive hct),
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  exact PEqualBQP.Outside.L_fnd_18.phase_kickback_diag c t x
