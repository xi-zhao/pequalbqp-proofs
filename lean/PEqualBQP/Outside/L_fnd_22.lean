import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_22

open PEqualBQP

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma sqrt2_sq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma inv_sqrt2_mul :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← sq, sqrt2_sq, one_div]

private lemma sum_bits_eq_update {n : ℕ} (q : Fin n) (x : Bits n) (f : Bits n → ℂ)
    (hf : ∀ z, (¬ ∀ j, j ≠ q → z j = x j) → f z = 0) :
    ∑ z : Bits n, f z = f (Function.update x q 0) + f (Function.update x q 1) := by
  have hne : Function.update x q 0 ≠ Function.update x q 1 := by
    intro h
    have hq := congrFun h q
    simp at hq
  rw [← Finset.sum_subset (Finset.subset_univ ({Function.update x q 0, Function.update x q 1} : Finset (Bits n)))]
  · exact Finset.sum_pair hne
  · intro z _ hznot
    apply hf z
    intro hz
    have hzeq : z = Function.update x q (z q) := by
      funext j
      by_cases hj : j = q
      · subst hj; simp
      · simp [hj, hz j hj]
    rcases fin2_cases (z q) with h0 | h1
    · rw [h0] at hzeq; exact hznot (by rw [hzeq]; simp)
    · rw [h1] at hzeq; exact hznot (by rw [hzeq]; simp)

private lemma onQubit_mul {n : ℕ} (q : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit q A * onQubit q B = onQubit q (A * B) := by
  ext x y
  simp only [Matrix.mul_apply]
  by_cases hxy : ∀ j, j ≠ q → x j = y j
  · rw [sum_bits_eq_update q x]
    · have hx0 : ∀ j, j ≠ q → x j = Function.update x q 0 j := fun j hj => by simp [hj]
      have hx1 : ∀ j, j ≠ q → x j = Function.update x q 1 j := fun j hj => by simp [hj]
      have hy0 : ∀ j, j ≠ q → Function.update x q 0 j = y j := fun j hj => by simp [hj, hxy j hj]
      have hy1 : ∀ j, j ≠ q → Function.update x q 1 j = y j := fun j hj => by simp [hj, hxy j hj]
      simp only [onQubit, Matrix.of_apply, Function.update_self, Matrix.mul_apply, Fin.sum_univ_two]
      rw [ite_eq_left hx0, ite_eq_left hy0, ite_eq_left hx1, ite_eq_left hy1, ite_eq_left hxy]
    · intro z hz
      have hxz : ¬ ∀ j, j ≠ q → x j = z j := fun h => hz (fun j hj => (h j hj).symm)
      simp [onQubit, hxz]
  · simp only [onQubit, Matrix.of_apply, ite_eq_right hxy]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hxz : ∀ j, j ≠ q → x j = z j
    · have hzy : ¬ ∀ j, j ≠ q → z j = y j := fun h =>
        hxy (fun j hj => (hxz j hj).trans (h j hj))
      simp [hzy]
    · simp [hxz]

private lemma matH_mul_matZ_mul_matH : matH * (matZ * matH) = matX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matH, matZ, matX, Matrix.mul_apply, Fin.sum_univ_two]
  · have h : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
        -((Real.sqrt 2 : ℂ)⁻¹ * (-1 / (Real.sqrt 2 : ℂ))) =
        2 * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
    rw [h, inv_sqrt2_mul]; norm_num
  · have h : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
        -(-1 / (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) =
        2 * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
    rw [h, inv_sqrt2_mul]; norm_num
  · ring

private lemma hzh_eq_x {n : ℕ} (q : Fin n) :
    Circuit.mat [Gate.H q, Gate.Z q, Gate.H q] = (Gate.X q).mat := by
  change onQubit q matH * (onQubit q matZ * (onQubit q matH * 1)) = onQubit q matX
  rw [mul_one, onQubit_mul, onQubit_mul, matH_mul_matZ_mul_matH]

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
  · intro h
    exact absurd (Finset.mem_univ (f x)) h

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

private lemma flipBit_involutive {n : ℕ} (q : Fin n) (x : Bits n) :
    flipBit q (flipBit q x) = x := by
  funext j
  simp only [flipBit]
  by_cases hj : j = q
  · subst hj
    simp only [Function.update_self]
    rcases fin2_cases (x j) with h | h <;> simp [h]
  · simp [Function.update_of_ne hj]

private lemma cnotMap_apply_ctrl {n : ℕ} {c t : Fin n} (hct : c ≠ t) (x : Bits n) :
    cnotMap c t x c = x c := by
  by_cases hxc : x c = 0
  · simp [cnotMap, hxc]
  · simp [cnotMap, hxc, flipBit, Function.update_of_ne hct]

private lemma cnotMap_involutive {n : ℕ} {c t : Fin n} (hct : c ≠ t) (x : Bits n) :
    cnotMap c t (cnotMap c t x) = x := by
  by_cases hxc : x c = 0
  · simp [cnotMap, hxc]
  · have hfc : flipBit t x c = x c := by simp [flipBit, Function.update_of_ne hct]
    simp only [cnotMap, hxc, ite_false, hfc, flipBit_involutive]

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

private lemma cnot_conj_z_ctrl {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    Circuit.mat [Gate.CNOT c t, Gate.Z c, Gate.CNOT c t] = (Gate.Z c).mat := by
  change controlled c t matX * (onQubit c matZ * (controlled c t matX * 1)) = onQubit c matZ
  rw [mul_one, controlled_matX_eq_permMat hct, onQubit_matZ_eq_diagonal c,
    permMat_mul_diagonal_mul_permMat (cnotMap c t) (cnotMap_involutive hct)]
  congr 1
  funext x
  rw [cnotMap_apply_ctrl hct]

private lemma cnot_conj_flipBit {n : ℕ} {c t : Fin n} (hct : c ≠ t) (x : Bits n) :
    cnotMap c t (flipBit t (cnotMap c t x)) = flipBit t x := by
  by_cases hxc : x c = 0
  · have hfc : flipBit t x c = 0 := by simp [flipBit, Function.update_of_ne hct, hxc]
    simp [cnotMap, hxc, hfc]
  · simp only [cnotMap, hxc, ite_false, flipBit_involutive]

private lemma cnot_conj_x_targ {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    Circuit.mat [Gate.CNOT c t, Gate.X t, Gate.CNOT c t] = (Gate.X t).mat := by
  change controlled c t matX * (onQubit t matX * (controlled c t matX * 1)) = onQubit t matX
  rw [mul_one, controlled_matX_eq_permMat hct, onQubit_matX_eq_permMat t,
    permMat_mul, permMat_mul]
  congr 1
  funext x
  exact cnot_conj_flipBit hct x

end PEqualBQP.Outside.L_fnd_22

theorem PEqualBQP.Outside.L_fnd_22 :
    (∀ (n : ℕ) (q : Fin n),
      PEqualBQP.Circuit.mat [PEqualBQP.Gate.H q, PEqualBQP.Gate.Z q, PEqualBQP.Gate.H q] =
        (PEqualBQP.Gate.X q).mat) ∧
    (∀ (n : ℕ) (c t : Fin n), c ≠ t →
      PEqualBQP.Circuit.mat [PEqualBQP.Gate.CNOT c t, PEqualBQP.Gate.Z c, PEqualBQP.Gate.CNOT c t] =
        (PEqualBQP.Gate.Z c).mat ∧
      PEqualBQP.Circuit.mat [PEqualBQP.Gate.CNOT c t, PEqualBQP.Gate.X t, PEqualBQP.Gate.CNOT c t] =
        (PEqualBQP.Gate.X t).mat) :=
  ⟨fun _ q => PEqualBQP.Outside.L_fnd_22.hzh_eq_x q,
   fun _ _ _ hct =>
     ⟨PEqualBQP.Outside.L_fnd_22.cnot_conj_z_ctrl hct,
      PEqualBQP.Outside.L_fnd_22.cnot_conj_x_targ hct⟩⟩
