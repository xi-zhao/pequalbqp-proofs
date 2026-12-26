import Mathlib.Tactic.FinCases
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_23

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

private lemma flipBit_involutive {n : ℕ} (q : Fin n) (x : Bits n) :
    flipBit q (flipBit q x) = x := by
  funext j
  simp only [flipBit]
  by_cases hj : j = q
  · subst hj
    simp only [Function.update_self]
    rcases fin2_cases (x j) with h | h <;> simp [h]
  · simp [Function.update_of_ne hj]

private lemma cnotMap_involutive {n : ℕ} {c t : Fin n} (hct : c ≠ t) (x : Bits n) :
    cnotMap c t (cnotMap c t x) = x := by
  by_cases hxc : x c = 0
  · simp [cnotMap, hxc]
  · have hfc : flipBit t x c = x c := by simp [flipBit, Function.update_of_ne hct]
    simp only [cnotMap, hxc, ite_false, hfc, flipBit_involutive]

private lemma mulVec_permMat {n : ℕ} (f : Bits n → Bits n) (v : Amp n) (x : Bits n) :
    Matrix.mulVec (permMat f) v x = v (f x) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro z _ hzf
    simp [hzf]
  · intro h
    exact absurd (Finset.mem_univ (f x)) h

private lemma foldl_mul_right {n : ℕ} (C : Circuit n) (M : Op n) :
    C.foldl (fun U g => g.mat * U) M = Circuit.mat C * M := by
  induction C generalizing M with
  | nil => simp [Circuit.mat]
  | cons g C ih =>
    simp only [Circuit.mat, List.foldl_cons, mul_one]
    rw [ih (g.mat * M), ih g.mat, Matrix.mul_assoc]

private lemma circuit_mat_append {n : ℕ} (C₁ C₂ : Circuit n) :
    Circuit.mat (C₁ ++ C₂) = Circuit.mat C₂ * Circuit.mat C₁ := by
  simp only [Circuit.mat, List.foldl_append]
  exact foldl_mul_right C₂ (Circuit.mat C₁)

private def prefixOnes (n k : ℕ) : Bits n :=
  fun i => if i.val < k then 1 else 0

private lemma prefixOnes_self (n : ℕ) : prefixOnes n n = fun _ => 1 := by
  funext i
  simp [prefixOnes, i.isLt]

private lemma cnotMap_zero {n : ℕ} (c t : Fin n) : cnotMap c t 0 = 0 := by
  simp [cnotMap]

private lemma cnotMap_prefixOnes {n k : ℕ} (hn : 1 ≤ n) (hk : k + 1 < n) :
    cnotMap ⟨0, hn⟩ ⟨k + 1, hk⟩ (prefixOnes n (k + 1)) = prefixOnes n (k + 2) := by
  have h0 : prefixOnes n (k + 1) ⟨0, hn⟩ = 1 := by
    simp [prefixOnes]
  simp only [cnotMap, h0, one_ne_zero, ite_false, flipBit]
  funext j
  by_cases hj : j = ⟨k + 1, hk⟩
  · subst hj
    simp [prefixOnes]
  · rw [Function.update_of_ne hj]
    have hval : j.val ≠ k + 1 := fun h => hj (Fin.ext h)
    have hiff : j.val < k + 1 ↔ j.val < k + 2 := by omega
    simp [prefixOnes, hiff]

private def ghzCircuit {n : ℕ} (hn : 1 ≤ n) : (k : ℕ) → k < n → Circuit n
  | 0, _ => [Gate.H ⟨0, hn⟩]
  | k + 1, hk => ghzCircuit hn k (Nat.lt_of_succ_lt hk) ++ [Gate.CNOT ⟨0, hn⟩ ⟨k + 1, hk⟩]

private lemma ghzCircuit_isClifford {n : ℕ} (hn : 1 ≤ n) :
    ∀ (k : ℕ) (hk : k < n), Circuit.IsClifford (ghzCircuit hn k hk)
  | 0, _ => by
      intro g hg
      simp only [ghzCircuit, List.mem_singleton] at hg
      subst hg
      rfl
  | k + 1, hk => by
      intro g hg
      simp only [ghzCircuit, List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact ghzCircuit_isClifford hn k (Nat.lt_of_succ_lt hk) g hg
      · rfl

private lemma out_H0 {n : ℕ} (hn : 1 ≤ n) (x : Bits n) :
    Circuit.out [Gate.H ⟨0, hn⟩] x =
      if x = 0 ∨ x = prefixOnes n 1 then 1 / (Real.sqrt 2 : ℂ) else 0 := by
  unfold Circuit.out
  change Matrix.mulVec (onQubit ⟨0, hn⟩ matH * 1) (ket0 n) x = _
  rw [mul_one, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (0 : Bits n)]
  · simp only [ket0, ite_true, mul_one, onQubit, Matrix.of_apply, Pi.zero_apply]
    have hiff : (∀ j : Fin n, j ≠ ⟨0, hn⟩ → x j = 0) ↔ x = 0 ∨ x = prefixOnes n 1 := by
      constructor
      · intro hall
        rcases fin2_cases (x ⟨0, hn⟩) with hx0 | hx1
        · left
          funext j
          by_cases hj : j = ⟨0, hn⟩
          · subst hj; exact hx0
          · exact hall j hj
        · right
          funext j
          by_cases hj : j = ⟨0, hn⟩
          · subst hj; simp [prefixOnes, hx1]
          · have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
            have hnot : ¬ j.val < 1 := by omega
            simp [prefixOnes, hnot, hall j hj]
      · rintro (rfl | rfl) j hj
        · rfl
        · have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
          have hnot : ¬ j.val < 1 := by omega
          simp [prefixOnes, hnot]
    have hmat : matH (x ⟨0, hn⟩) 0 = 1 / (Real.sqrt 2 : ℂ) := by
      rcases fin2_cases (x ⟨0, hn⟩) with h | h <;> simp [matH, h]
    by_cases hcond : ∀ j : Fin n, j ≠ ⟨0, hn⟩ → x j = 0
    · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond), hmat]
    · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (hiff.mpr h))]
  · intro y _ hy0
    simp [ket0, hy0]
  · intro h
    exact absurd (Finset.mem_univ (0 : Bits n)) h

private lemma ghzCircuit_out {n : ℕ} (hn : 1 ≤ n) :
    ∀ (k : ℕ) (hk : k < n) (x : Bits n),
      Circuit.out (ghzCircuit hn k hk) x =
        if x = 0 ∨ x = prefixOnes n (k + 1) then 1 / (Real.sqrt 2 : ℂ) else 0
  | 0, _, x => out_H0 hn x
  | k + 1, hk, x => by
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hneq : (⟨0, hn⟩ : Fin n) ≠ ⟨k + 1, hk⟩ := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      have hstep :
          Circuit.out (ghzCircuit hn (k + 1) hk) x =
            Circuit.out (ghzCircuit hn k hk') (cnotMap ⟨0, hn⟩ ⟨k + 1, hk⟩ x) := by
        unfold Circuit.out
        simp only [ghzCircuit]
        rw [circuit_mat_append, ← Matrix.mulVec_mulVec]
        have hmat : Circuit.mat [Gate.CNOT ⟨0, hn⟩ ⟨k + 1, hk⟩] =
            permMat (cnotMap ⟨0, hn⟩ ⟨k + 1, hk⟩) := by
          change controlled ⟨0, hn⟩ ⟨k + 1, hk⟩ matX * 1 = _
          rw [mul_one]
          exact controlled_matX_eq_permMat hneq
        rw [hmat, mulVec_permMat]
      rw [hstep, ghzCircuit_out hn k hk']
      have hinv := cnotMap_involutive hneq
      have h0iff : cnotMap ⟨0, hn⟩ ⟨k + 1, hk⟩ x = 0 ↔ x = 0 := by
        constructor
        · intro h
          have := congrArg (cnotMap ⟨0, hn⟩ ⟨k + 1, hk⟩) h
          rw [hinv, cnotMap_zero] at this
          exact this
        · intro h
          rw [h, cnotMap_zero]
      have h1iff :
          cnotMap ⟨0, hn⟩ ⟨k + 1, hk⟩ x = prefixOnes n (k + 1) ↔
            x = prefixOnes n (k + 2) := by
        constructor
        · intro h
          have := congrArg (cnotMap ⟨0, hn⟩ ⟨k + 1, hk⟩) h
          rw [hinv, cnotMap_prefixOnes hn hk] at this
          exact this
        · intro h
          rw [h, ← cnotMap_prefixOnes hn hk, hinv]
      simp only [h0iff, h1iff]

private lemma exists_ghz {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : Circuit n,
      Circuit.IsClifford C ∧
      ∀ x : Bits n,
        Circuit.out C x = if x = 0 ∨ x = (fun _ => 1) then 1 / (Real.sqrt 2 : ℂ) else 0 := by
  have hk : n - 1 < n := by omega
  refine ⟨ghzCircuit hn (n - 1) hk, ghzCircuit_isClifford hn (n - 1) hk, ?_⟩
  intro x
  rw [ghzCircuit_out hn (n - 1) hk x]
  have heq : n - 1 + 1 = n := by omega
  rw [heq, prefixOnes_self]

end PEqualBQP.Outside.L_fnd_23

theorem PEqualBQP.Outside.L_fnd_23 :
    ∀ n : ℕ, 1 ≤ n →
      ∃ C : PEqualBQP.Circuit n,
        PEqualBQP.Circuit.IsClifford C ∧
        ∀ x : PEqualBQP.Bits n,
          PEqualBQP.Circuit.out C x =
            if x = 0 ∨ x = (fun _ => 1) then 1 / (Real.sqrt 2 : ℂ) else 0 := by
  intro n hn
  exact PEqualBQP.Outside.L_fnd_23.exists_ghz hn
