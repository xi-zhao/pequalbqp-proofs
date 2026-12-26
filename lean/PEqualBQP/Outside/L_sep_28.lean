import Mathlib.Tactic.Linarith
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sep_28

variable {n : ℕ}

private def history (Q : List Bool → Bits n) (f : Bits n → Bool) (q : ℕ) : List Bool :=
  Nat.rec ([] : List Bool) (fun _ hist => hist ++ [f (Q hist)]) q

private lemma history_succ (Q : List Bool → Bits n) (f : Bits n → Bool) (q : ℕ) :
    history Q f (q + 1) = history Q f q ++ [f (Q (history Q f q))] := rfl

-- Fix the seed. Only points queried on the zero transcript can change it.
-- Repeated queries contribute at most one element to the set.
private lemma zero_path (Q : List Bool → Bits n) (q : ℕ) :
    ∃ S : Finset (Bits n), S.card ≤ q ∧ ∀ x ∉ S,
      history Q (fun y => decide (y = x)) q = history Q (fun _ => false) q := by
  induction q with
  | zero => exact ⟨∅, le_rfl, fun _ _ => rfl⟩
  | succ q ih =>
    obtain ⟨S, bound, same⟩ := ih
    let y := Q (history Q (fun _ => false) q)
    refine ⟨insert y S, (Finset.card_insert_le y S).trans (Nat.succ_le_succ bound), ?_⟩
    intro x hx
    have h : x ≠ y ∧ x ∉ S := by simpa only [Finset.mem_insert, not_or] using hx
    rw [history_succ, history_succ, same x h.2]
    simp [show Q (history Q (fun _ => false) q) ≠ x from h.1.symm]

-- When this seed rejects the zero input, at least N - q marked inputs
-- are also rejected. Weight each of these errors by the seed probability.
private lemma seed_bound (q : ℕ) (Q : List Bool → Bits n) (out : List Bool → Bool)
    (w : ℝ) (hw : 0 ≤ w) :
    ((Fintype.card (Bits n) : ℝ) - q) *
      (w - if out (history Q (fun _ => false) q) = true then w else 0) ≤
    ∑ x : Bits n, if out (history Q (fun y => decide (y = x)) q) = false then w else 0 := by
  cases h : out (history Q (fun _ => false) q) with
  | true =>
    simp only [ite_true, sub_self, mul_zero]
    exact Finset.sum_nonneg (fun _ _ => by split; exact hw; exact le_rfl)
  | false =>
    simp only [Bool.false_eq_true, ite_false, sub_zero]
    obtain ⟨S, bound, same⟩ := zero_path Q q
    let B := Finset.univ.filter (fun x : Bits n =>
      out (history Q (fun y => decide (y = x)) q) = false)
    have cover : Finset.univ ⊆ S ∪ B := by
      intro x _
      by_cases hx : x ∈ S
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [same x hx, h]⟩)
    have count : Fintype.card (Bits n) ≤ q + B.card := by
      rw [← Finset.card_univ]
      exact (Finset.card_le_card cover).trans
        ((Finset.card_union_le S B).trans (Nat.add_le_add_right bound _))
    have countR : (Fintype.card (Bits n) : ℝ) ≤ (q : ℝ) + B.card := by exact_mod_cast count
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr countR) hw

end PEqualBQP.Outside.L_sep_28

open PEqualBQP PEqualBQP.Outside.L_sep_28

theorem PEqualBQP.Outside.L_sep_28 :
    ∀ (n q m : ℕ) (p : Fin m → ℝ) (Q : Fin m → List Bool → Bits n)
      (out : Fin m → List Bool → Bool),
    1 ≤ n → (∀ i : Fin m, 0 ≤ p i) → (∑ i : Fin m, p i = 1) →
    let run (i : Fin m) (f : Bits n → Bool) : Bool :=
      out i (Nat.rec ([] : List Bool) (fun _ hist => hist ++ [f (Q i hist)]) q)
    (∑ i : Fin m, if run i (fun _ => false) = true then p i else 0) ≤ (1 : ℝ) / 3 →
    (∀ x : Bits n, (∑ i : Fin m,
      if run i (fun y => decide (y = x)) = false then p i else 0) ≤ (1 : ℝ) / 3) →
    2 ^ n ≤ 2 * q := by
  intro n q m p Q out _ hp total run err0 err1
  let N : ℝ := Fintype.card (Bits n)
  let e := ∑ i : Fin m, if run i (fun _ => false) = true then p i else 0
  -- Sum the lower bound over seeds, then use the error bound at each marked point.
  have bound := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => seed_bound q (Q i) (out i) (p i) (hp i))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, total, Finset.sum_comm] at bound
  have aggregate : (N - q) * (1 - e) ≤ N * (1 / 3) := by
    apply bound.trans
    calc
      _ ≤ ∑ _x : Bits n, (1 : ℝ) / 3 := Finset.sum_le_sum (fun x _ => err1 x)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have result : N ≤ 2 * (q : ℝ) := by
    by_cases h : N ≤ q
    · linarith [Nat.cast_nonneg (α := ℝ) q]
    · have low : (2 : ℝ) / 3 ≤ 1 - e := by
        change e ≤ (1 : ℝ) / 3 at err0
        linarith
      have hq := mul_le_mul_of_nonneg_left low (sub_nonneg.mpr (not_le.mp h).le)
      linarith [hq.trans aggregate]
  have size : Fintype.card (Bits n) = 2 ^ n := by simp [Bits]
  unfold N at result
  rw [size] at result
  exact_mod_cast result
