import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_fnd_41
open PEqualBQP

lemma sum_bits_eq_update {n : ℕ} (q : Fin n) (x : Bits n) (f : Bits n → ℂ)
    (hf : ∀ z, (¬ ∀ j, j ≠ q → z j = x j) → f z = 0) :
    ∑ z : Bits n, f z = f (Function.update x q 0) + f (Function.update x q 1) := by
  have hne : Function.update x q 0 ≠ Function.update x q 1 := by
    intro h
    have hq := congrFun h q
    simp at hq
  rw [← Finset.sum_subset (Finset.subset_univ
    ({Function.update x q 0, Function.update x q 1} : Finset (Bits n)))]
  · exact Finset.sum_pair hne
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

lemma onQubit_mulVec {n : ℕ} (q : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Amp n) (x : Bits n) :
    Matrix.mulVec (onQubit q g) v x =
      g (x q) 0 * v (Function.update x q 0) + g (x q) 1 * v (Function.update x q 1) := by
  rw [Matrix.mulVec, dotProduct, sum_bits_eq_update q x]
  · have h0 : ∀ j, j ≠ q → x j = Function.update x q 0 j :=
      fun j hj => (Function.update_of_ne hj _ _).symm
    have h1 : ∀ j, j ≠ q → x j = Function.update x q 1 j :=
      fun j hj => (Function.update_of_ne hj _ _).symm
    simp only [onQubit, Matrix.of_apply, Function.update_self, ite_eq_left h0, ite_eq_left h1]
  · intro z hz
    have hxz : ¬ ∀ j, j ≠ q → x j = z j := fun h => hz (fun j hj => (h j hj).symm)
    simp [onQubit, hxz]

lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

lemma Z_mulVec {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.Z q).mat.mulVec v x = if x q = 0 then v x else - v x := by
  change Matrix.mulVec (onQubit q matZ) v x = _
  rw [onQubit_mulVec]
  rcases fin2_cases (x q) with h | h
  · have e : Function.update x q 0 = x := by rw [← h]; exact Function.update_eq_self q x
    rw [h, e]; simp [matZ]
  · have e : Function.update x q 1 = x := by rw [← h]; exact Function.update_eq_self q x
    rw [h, e]; simp [matZ]

lemma X_mulVec {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.X q).mat.mulVec v x =
      if x q = 0 then v (Function.update x q 1) else v (Function.update x q 0) := by
  change Matrix.mulVec (onQubit q matX) v x = _
  rw [onQubit_mulVec]
  rcases fin2_cases (x q) with h | h
  · rw [h]; simp [matX]
  · rw [h]; simp [matX]

lemma CNOT_mulVec {n : ℕ} (c t : Fin n) (hct : c ≠ t) (v : Amp n) (x : Bits n) :
    (Gate.CNOT c t).mat.mulVec v x =
      if x c = 0 then v x else (Gate.X t).mat.mulVec v x := by
  by_cases h : x c = 0
  · rw [if_pos h]
    simp only [Gate.mat, controlled, Matrix.mulVec, dotProduct, Matrix.of_apply, if_neg hct, if_pos h]
    simp
  · rw [if_neg h]
    simp only [Gate.mat, controlled, Matrix.mulVec, dotProduct, Matrix.of_apply, if_neg hct, if_neg h,
      onQubit]

lemma bits3_zero (x : Bits 3) : x = 0 ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2⟩
    funext i; fin_cases i <;> assumption

lemma bits3_one (x : Bits 3) : x = (fun _ => 1) ↔ x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2⟩
    funext i; fin_cases i <;> assumption

end PEqualBQP.Outside.L_fnd_41

open PEqualBQP PEqualBQP.Outside.L_fnd_41

theorem PEqualBQP.Outside.L_fnd_41 : let enc : PEqualBQP.Circuit 3 := [PEqualBQP.Gate.CNOT 0 1, PEqualBQP.Gate.CNOT 0 2]; let S₁ : PEqualBQP.Op 3 := (PEqualBQP.Gate.Z 0).mat * (PEqualBQP.Gate.Z 1).mat; let S₂ : PEqualBQP.Op 3 := (PEqualBQP.Gate.Z 1).mat * (PEqualBQP.Gate.Z 2).mat; enc.IsClifford ∧ ∀ (α β : ℂ), let ψ : PEqualBQP.Amp 3 := enc.mat.mulVec (fun x => if x 1 = 0 ∧ x 2 = 0 then (if x 0 = 0 then α else β) else 0); (∀ x : PEqualBQP.Bits 3, ψ x = if x = 0 then α else if x = (fun _ => 1) then β else 0) ∧ S₁.mulVec ψ = ψ ∧ S₂.mulVec ψ = ψ ∧ S₁.mulVec ((PEqualBQP.Gate.X 0).mat.mulVec ψ) = -((PEqualBQP.Gate.X 0).mat.mulVec ψ) ∧ S₂.mulVec ((PEqualBQP.Gate.X 0).mat.mulVec ψ) = (PEqualBQP.Gate.X 0).mat.mulVec ψ ∧ S₁.mulVec ((PEqualBQP.Gate.X 1).mat.mulVec ψ) = -((PEqualBQP.Gate.X 1).mat.mulVec ψ) ∧ S₂.mulVec ((PEqualBQP.Gate.X 1).mat.mulVec ψ) = -((PEqualBQP.Gate.X 1).mat.mulVec ψ) ∧ S₁.mulVec ((PEqualBQP.Gate.X 2).mat.mulVec ψ) = (PEqualBQP.Gate.X 2).mat.mulVec ψ ∧ S₂.mulVec ((PEqualBQP.Gate.X 2).mat.mulVec ψ) = -((PEqualBQP.Gate.X 2).mat.mulVec ψ) := by
  intro enc S₁ S₂
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  refine ⟨?_, ?_⟩
  · simp [enc, Circuit.IsClifford, Gate.isT]
  intro α β ψ
  let ψ' : Amp 3 := fun x =>
    if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 then α else if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 then β else 0
  have hψ : ψ = ψ' := by
    funext x
    simp only [ψ, ψ', enc, Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one,
      ← Matrix.mulVec_mulVec, CNOT_mulVec 0 2 h02, CNOT_mulVec 0 1 h01, X_mulVec,
      Function.update_apply]
    rcases fin2_cases (x 0) with a | a <;> rcases fin2_cases (x 1) with b | b <;>
      rcases fin2_cases (x 2) with c | c <;> simp [a, b, c]
  have hS₁ : ∀ v : Amp 3, ∀ x, S₁.mulVec v x =
      if x 0 = 0 then (if x 1 = 0 then v x else - v x) else - (if x 1 = 0 then v x else - v x) := by
    intro v x
    simp only [S₁, ← Matrix.mulVec_mulVec, Z_mulVec]
  have hS₂ : ∀ v : Amp 3, ∀ x, S₂.mulVec v x =
      if x 1 = 0 then (if x 2 = 0 then v x else - v x) else - (if x 2 = 0 then v x else - v x) := by
    intro v x
    simp only [S₂, ← Matrix.mulVec_mulVec, Z_mulVec]
  clear_value ψ S₁ S₂ enc
  subst hψ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [ψ', bits3_zero, bits3_one]
  all_goals
    funext x
    simp only [hS₁, hS₂, X_mulVec, Pi.neg_apply, ψ', Function.update_apply]
    rcases fin2_cases (x 0) with a | a <;> rcases fin2_cases (x 1) with b | b <;>
      rcases fin2_cases (x 2) with c | c <;> simp [a, b, c]
