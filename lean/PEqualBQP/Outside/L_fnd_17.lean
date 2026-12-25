import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_17

open PEqualBQP

private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma inv_sqrt2_sq :
    (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    simpa only [pow_two] using sqrt2_sq
  rw [div_mul_div_comm, hs, one_mul]

private lemma matH_mul_matH : matH * matH = 1 := by
  let a : ℂ := 1 / (Real.sqrt 2 : ℂ)
  have h : a * a = 1 / 2 := inv_sqrt2_sq
  have hh : matH = !![a, a; a, -a] := by
    unfold matH
    rw [neg_div]
  rw [hh]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, neg_mul, mul_neg, h] <;> norm_num

private lemma matH_mul_X_mul_H : matH * (matX * matH) = matZ := by
  let a : ℂ := 1 / (Real.sqrt 2 : ℂ)
  have h : a * a = 1 / 2 := inv_sqrt2_sq
  have hh : matH = !![a, a; a, -a] := by
    unfold matH
    rw [neg_div]
  rw [hh]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matX, matZ, Matrix.mul_apply, Fin.sum_univ_two, neg_mul, mul_neg, h] <;> norm_num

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

private lemma onQubit_mul {n : ℕ} (q : Fin n)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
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
      simp only [onQubit, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Function.update_self, ite_eq_left hxy, ite_eq_left h0x, ite_eq_left h1x, ite_eq_left h0y, ite_eq_left h1y]
    · intro z hz
      have hxz : ¬ ∀ j, j ≠ q → x j = z j :=
        fun h => hz fun j hj => (h j hj).symm
      simp only [onQubit, Matrix.of_apply, hxz, ite_false, zero_mul]
  · simp only [onQubit, Matrix.of_apply, hxy, ite_false]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hxz : ∀ j, j ≠ q → x j = z j
    · have hzy : ¬ ∀ j, j ≠ q → z j = y j :=
        fun h => hxy fun j hj => (hxz j hj).trans (h j hj)
      simp [hzy]
    · simp [hxz]

private lemma onQubit_one {n : ℕ} (q : Fin n) :
    onQubit q (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : ∀ j, j ≠ q → x j = y j
  · rw [ite_eq_left hxy]
    by_cases hxq : x q = y q
    · have heq : x = y := by
        funext j
        by_cases hj : j = q
        · subst hj; exact hxq
        · exact hxy j hj
      simp [heq]
    · have hne : x ≠ y := fun h => hxq (congrFun h q)
      simp [hxq, hne]
  · have hne : x ≠ y := fun h => hxy fun j _ => by rw [h]
    rw [ite_eq_right hxy, ite_eq_right hne]

private def ctrlPair {n : ℕ} (c t : Fin n)
    (A0 A1 : Matrix (Fin 2) (Fin 2) ℂ) : Op n :=
  Matrix.of fun x y =>
    if ∀ j, j ≠ t → x j = y j then
      (if x c = 0 then A0 else A1) (x t) (y t)
    else 0

private lemma onQubit_eq_ctrlPair {n : ℕ} (c t : Fin n)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit t A = ctrlPair c t A A := by
  ext x y
  simp [onQubit, ctrlPair]

private lemma controlled_eq_ctrlPair {n : ℕ} {c t : Fin n} (hct : c ≠ t)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    controlled c t A = ctrlPair c t 1 A := by
  ext x y
  simp only [controlled, ctrlPair, Matrix.of_apply, hct, ite_false]
  by_cases hxc : x c = 0
  · simp only [hxc, ite_true]
    by_cases hxy : ∀ j, j ≠ t → x j = y j
    · rw [ite_eq_left hxy]
      simp only [Matrix.one_apply]
      by_cases hxt : x t = y t
      · have heq : x = y := by
          funext j
          by_cases hj : j = t
          · subst hj; exact hxt
          · exact hxy j hj
        simp [heq]
      · have hne : x ≠ y := fun h => hxt (congrFun h t)
        simp [hxt, hne]
    · have hne : x ≠ y := fun h => hxy fun j _ => by rw [h]
      rw [ite_eq_right hxy, ite_eq_right hne]
  · simp [hxc]

private lemma ctrlPair_mul {n : ℕ} {c t : Fin n} (hct : c ≠ t)
    (A0 A1 B0 B1 : Matrix (Fin 2) (Fin 2) ℂ) :
    ctrlPair c t A0 A1 * ctrlPair c t B0 B1 =
      ctrlPair c t (A0 * B0) (A1 * B1) := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases hxy : ∀ j, j ≠ t → x j = y j
  · rw [sum_bits_eq_update t x]
    · have h0x : ∀ j, j ≠ t → x j = Function.update x t 0 j :=
        fun j hj => (Function.update_of_ne hj _ _).symm
      have h1x : ∀ j, j ≠ t → x j = Function.update x t 1 j :=
        fun j hj => (Function.update_of_ne hj _ _).symm
      have h0y : ∀ j, j ≠ t → Function.update x t 0 j = y j := by
        intro j hj; rw [Function.update_of_ne hj]; exact hxy j hj
      have h1y : ∀ j, j ≠ t → Function.update x t 1 j = y j := by
        intro j hj; rw [Function.update_of_ne hj]; exact hxy j hj
      have h0c : Function.update x t 0 c = x c := Function.update_of_ne hct 0 x
      have h1c : Function.update x t 1 c = x c := Function.update_of_ne hct 1 x
      simp only [ctrlPair, Matrix.of_apply, ite_eq_left hxy, ite_eq_left h0x, ite_eq_left h1x,
        ite_eq_left h0y, ite_eq_left h1y, h0c, h1c, Function.update_self]
      by_cases hxc : x c = 0
      · simp [hxc, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [hxc, Matrix.mul_apply, Fin.sum_univ_two]
    · intro z hz
      have hxz : ¬ ∀ j, j ≠ t → x j = z j :=
        fun h => hz fun j hj => (h j hj).symm
      simp only [ctrlPair, Matrix.of_apply, hxz, ite_false, zero_mul]
  · simp only [ctrlPair, Matrix.of_apply, hxy, ite_false]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hxz : ∀ j, j ≠ t → x j = z j
    · have hzy : ¬ ∀ j, j ≠ t → z j = y j :=
        fun h => hxy fun j hj => (hxz j hj).trans (h j hj)
      simp [hzy]
    · simp [hxz]

end PEqualBQP.Outside.L_fnd_17

theorem PEqualBQP.Outside.L_fnd_17 :
    ∀ (n : ℕ) (c t : Fin n),
      PEqualBQP.Circuit.mat
        [PEqualBQP.Gate.H t, PEqualBQP.Gate.CNOT c t, PEqualBQP.Gate.H t] =
      (PEqualBQP.Gate.CZ c t).mat := by
  intro n c t
  change PEqualBQP.onQubit t PEqualBQP.matH *
      (PEqualBQP.controlled c t PEqualBQP.matX * (PEqualBQP.onQubit t PEqualBQP.matH * 1)) =
    PEqualBQP.controlled c t PEqualBQP.matZ
  rw [mul_one]
  by_cases hct : c = t
  · subst hct
    have hx1 : PEqualBQP.controlled c c PEqualBQP.matX = 1 := by
      ext x y
      simp [PEqualBQP.controlled, Matrix.one_apply]
    have hz1 : PEqualBQP.controlled c c PEqualBQP.matZ = 1 := by
      ext x y
      simp [PEqualBQP.controlled, Matrix.one_apply]
    rw [hx1, hz1, one_mul,
      PEqualBQP.Outside.L_fnd_17.onQubit_mul,
      PEqualBQP.Outside.L_fnd_17.matH_mul_matH,
      PEqualBQP.Outside.L_fnd_17.onQubit_one]
  · rw [PEqualBQP.Outside.L_fnd_17.onQubit_eq_ctrlPair c t PEqualBQP.matH,
      PEqualBQP.Outside.L_fnd_17.controlled_eq_ctrlPair hct PEqualBQP.matX,
      PEqualBQP.Outside.L_fnd_17.controlled_eq_ctrlPair hct PEqualBQP.matZ,
      PEqualBQP.Outside.L_fnd_17.ctrlPair_mul hct,
      PEqualBQP.Outside.L_fnd_17.ctrlPair_mul hct,
      one_mul,
      PEqualBQP.Outside.L_fnd_17.matH_mul_matH,
      PEqualBQP.Outside.L_fnd_17.matH_mul_X_mul_H]
