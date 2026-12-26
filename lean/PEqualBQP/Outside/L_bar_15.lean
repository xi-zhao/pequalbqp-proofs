import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_bar_15

variable {n : ℕ}

-- A complemented phase oracle contributes the same global sign at every query.
private lemma sign (C : OCircuit n) (f : Bits n → Bool) :
    OCircuit.mat (fun x => !(f x)) C = OCircuit.mat f C ∨
    OCircuit.mat (fun x => !(f x)) C = -OCircuit.mat f C := by
  have flip : phaseOracle (fun x => !(f x)) = -phaseOracle f := by
    ext i j
    by_cases e : i = j
    · subst j
      cases h : f i <;> simp [phaseOracle, h]
    · simp [phaseOracle, e]
  induction C using List.reverseRecOn with
  | nil => left; rfl
  | append_singleton C g ih =>
    cases g with
    | none =>
      have query (u : Bits n → Bool) :
          OCircuit.mat u (C ++ [none]) = phaseOracle u * OCircuit.mat u C := by
        simp [OCircuit.mat, List.foldl_append]
      rw [query, query, flip]
      rcases ih with h | h <;> simp [h]
    | some g =>
      have gate (u : Bits n → Bool) :
          OCircuit.mat u (C ++ [some g]) = g.mat * OCircuit.mat u C := by
        simp [OCircuit.mat, List.foldl_append]
      rw [gate, gate]
      rcases ih with h | h <;> simp [h]

private lemma same (C : OCircuit n) (S : Finset (Bits n)) (f : Bits n → Bool) :
    (∑ x ∈ S, Complex.normSq ((OCircuit.mat (fun y => !(f y)) C).mulVec (ket0 n) x)) =
    ∑ x ∈ S, Complex.normSq ((OCircuit.mat f C).mulVec (ket0 n) x) := by
  rcases sign C f with h | h <;> simp [h, Matrix.neg_mulVec]

end PEqualBQP.Outside.L_bar_15

open PEqualBQP PEqualBQP.Outside.L_bar_15

theorem PEqualBQP.Outside.L_bar_15 :
    ¬ (∃ (n : ℕ) (C : OCircuit n) (S : Finset (Bits n)), 1 ≤ n ∧ 2 * OCircuit.queries C < 2 ^ n ∧
    ∀ f : Bits n → Bool,
      (∑ x ∈ S, Complex.normSq (Matrix.mulVec (OCircuit.mat f C) (ket0 n) x)) =
        if (∃ x : Bits n, f x = true) then 1 else 0) := by
  rintro ⟨n, C, S, _, _, h⟩
  have eq := same C S (fun _ => false)
  rw [h, h] at eq
  simp at eq
