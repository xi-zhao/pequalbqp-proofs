import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_bar_25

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

private lemma no_query (C : OCircuit n) (h : OCircuit.queries C = 0)
    (u v : Bits n → Bool) : OCircuit.mat u C = OCircuit.mat v C := by
  induction C using List.reverseRecOn with
  | nil => rfl
  | append_singleton C g ih =>
    cases g with
    | none => simp [OCircuit.queries] at h
    | some g =>
      have last (f : Bits n → Bool) :
          OCircuit.mat f (C ++ [some g]) = g.mat * OCircuit.mat f C := by
        simp [OCircuit.mat, List.foldl_append]
      have prev : OCircuit.queries C = 0 := by simpa [OCircuit.queries] using h
      rw [last, last, ih prev]

end PEqualBQP.Outside.L_bar_25

open PEqualBQP PEqualBQP.Outside.L_bar_25

theorem PEqualBQP.Outside.L_bar_25 :
    ¬ (∃ (n : ℕ) (C : OCircuit n) (S : Finset (Bits n)), 1 ≤ n ∧ 2 * OCircuit.queries C < 2 ^ n ∧
    ∀ f : Bits n → Bool,
      (∑ x ∈ S, Complex.normSq (Matrix.mulVec (OCircuit.mat f C) (ket0 n) x)) =
        if (Finset.univ.filter (fun x : Bits n => f x = true)).card = 1 then 1 else 0) := by
  rintro ⟨n, C, S, _, bound, h⟩
  let f : Bits n → Bool := fun x => decide (x = 0)
  have one : (Finset.univ.filter (fun x => f x = true)).card = 1 := by
    have single : Finset.univ.filter (fun x => f x = true) = ({0} : Finset (Bits n)) := by
      ext x
      simp [f]
    rw [single, Finset.card_singleton]
  have yes := h f
  rw [ite_eq_left one] at yes
  by_cases hc : OCircuit.queries C = 0
  · rw [no_query C hc f (fun _ => false), h] at yes
    simp at yes
  · -- Now there are at least three inputs. The complement has more than one hit.
    have split := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun x => f x = true)
    rw [one, Finset.card_univ] at split
    have card : Fintype.card (Bits n) = 2 ^ n := by simp [Bits]
    have ne : (Finset.univ.filter (fun x => (!f x) = true)).card ≠ 1 := by
      simp only [Bool.not_eq_true, Bool.not_eq_true'] at split ⊢
      omega
    have eq := same C S f
    rw [yes, h, ite_eq_right ne] at eq
    exact zero_ne_one eq
