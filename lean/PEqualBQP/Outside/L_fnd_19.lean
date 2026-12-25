import Mathlib.Tactic.FinCases
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_19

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

private lemma cnotMap_eq_update_add {n : ℕ} (c t : Fin n) (y : Bits n) :
    cnotMap c t y = Function.update y t (y t + y c) := by
  funext j
  rcases fin2_cases (y c) with hc0 | hc1
  · simp only [cnotMap, hc0, ite_true, add_zero]
    by_cases hjt : j = t
    · subst hjt; simp
    · rw [Function.update_of_ne hjt]
  · simp only [cnotMap, hc1, one_ne_zero, ite_false, flipBit]
    by_cases hjt : j = t
    · subst hjt
      simp only [Function.update_self]
      rcases fin2_cases (y j) with ht | ht <;> simp [ht]
    · rw [Function.update_of_ne hjt, Function.update_of_ne hjt]

private def swapBits {n : ℕ} (a b : Fin n) (y : Bits n) : Bits n :=
  Function.update (Function.update y a (y b)) b (y a)

private lemma cnot_triple_eq_swap {n : ℕ} {a b : Fin n} (hab : a ≠ b) (y : Bits n) :
    cnotMap a b (cnotMap b a (cnotMap a b y)) = swapBits a b y := by
  rw [cnotMap_eq_update_add, cnotMap_eq_update_add, cnotMap_eq_update_add]
  funext j
  by_cases hjb : j = b
  · subst hjb
    simp only [swapBits, Function.update_self, Function.update_of_ne hab,
      Function.update_of_ne hab.symm]
    rcases fin2_cases (y a) with ha | ha <;> rcases fin2_cases (y j) with hb | hb <;>
      simp [ha, hb]
  · by_cases hja : j = a
    · subst hja
      simp only [swapBits, Function.update_self, Function.update_of_ne hab,
        Function.update_of_ne hab.symm]
      rcases fin2_cases (y j) with ha | ha <;> rcases fin2_cases (y b) with hb | hb <;>
        simp [ha, hb]
    · simp only [swapBits, Function.update_of_ne hja, Function.update_of_ne hjb]

private lemma swapBits_involutive {n : ℕ} {a b : Fin n} (hab : a ≠ b) (x : Bits n) :
    swapBits a b (swapBits a b x) = x := by
  funext j
  by_cases hjb : j = b
  · subst hjb
    simp only [swapBits, Function.update_self, Function.update_of_ne hab]
  · by_cases hja : j = a
    · subst hja
      simp only [swapBits, Function.update_self, Function.update_of_ne hab]
    · simp only [swapBits, Function.update_of_ne hja, Function.update_of_ne hjb]

private lemma mulVec_permMat_ket {n : ℕ} (f : Bits n → Bits n)
    (hinv : ∀ x, f (f x) = x) (x : Bits n) :
    Matrix.mulVec (permMat f) (ket x) = ket (f x) := by
  funext y
  rw [Matrix.mulVec, dotProduct]
  simp only [permMat, Matrix.of_apply, ket]
  rw [Finset.sum_eq_single x]
  · simp only [ite_true, mul_one]
    by_cases h : x = f y
    · have hy : y = f x := by rw [h, hinv]
      rw [ite_eq_left h, ite_eq_left hy]
    · have hy : y ≠ f x := fun hy => h (by rw [hy, hinv])
      rw [ite_eq_right h, ite_eq_right hy]
  · intro z _ hzx
    simp [hzx]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

end PEqualBQP.Outside.L_fnd_19

theorem PEqualBQP.Outside.L_fnd_19 :
    ∀ (n : ℕ) (a b : Fin n) (x : PEqualBQP.Bits n),
      a ≠ b →
      Matrix.mulVec
        (PEqualBQP.Circuit.mat
          [PEqualBQP.Gate.CNOT a b, PEqualBQP.Gate.CNOT b a, PEqualBQP.Gate.CNOT a b])
        (PEqualBQP.ket x) =
      PEqualBQP.ket (Function.update (Function.update x a (x b)) b (x a)) := by
  intro n a b x hab
  have hmat :
      PEqualBQP.Circuit.mat
        [PEqualBQP.Gate.CNOT a b, PEqualBQP.Gate.CNOT b a, PEqualBQP.Gate.CNOT a b] =
      PEqualBQP.Outside.L_fnd_19.permMat (PEqualBQP.Outside.L_fnd_19.swapBits a b) := by
    change PEqualBQP.controlled a b PEqualBQP.matX *
        (PEqualBQP.controlled b a PEqualBQP.matX *
          (PEqualBQP.controlled a b PEqualBQP.matX * 1)) =
      PEqualBQP.Outside.L_fnd_19.permMat (PEqualBQP.Outside.L_fnd_19.swapBits a b)
    rw [mul_one,
      PEqualBQP.Outside.L_fnd_19.controlled_matX_eq_permMat hab,
      PEqualBQP.Outside.L_fnd_19.controlled_matX_eq_permMat hab.symm,
      PEqualBQP.Outside.L_fnd_19.permMat_mul,
      PEqualBQP.Outside.L_fnd_19.permMat_mul]
    congr 1
    funext y
    exact PEqualBQP.Outside.L_fnd_19.cnot_triple_eq_swap hab y
  rw [hmat,
    PEqualBQP.Outside.L_fnd_19.mulVec_permMat_ket
      (PEqualBQP.Outside.L_fnd_19.swapBits a b)
      (PEqualBQP.Outside.L_fnd_19.swapBits_involutive hab) x]
  rfl
