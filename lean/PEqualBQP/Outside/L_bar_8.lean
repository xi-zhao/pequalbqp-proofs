import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_bar_8

open PEqualBQP

private noncomputable def step {n : ℕ} (f : Bits n → Bool) (o : Option (Gate n)) : Op n :=
  match o with
  | some g => g.mat
  | none => phaseOracle f

private lemma foldl_eq_of_not_mem_none {n : ℕ} (f g : Bits n → Bool) (D : OCircuit n) :
    none ∉ D → ∀ U : Op n,
      D.foldl (fun V o => step f o * V) U = D.foldl (fun V o => step g o * V) U := by
  induction D with
  | nil => intro _ U; rfl
  | cons o rest ih =>
      intro hmem U
      simp only [List.mem_cons, not_or] at hmem
      rcases hmem with ⟨hne, hrest⟩
      cases o with
      | none => exact absurd rfl hne
      | some gate => exact ih hrest _

private lemma ocircuit_mat_eq_of_queries_zero {n : ℕ} (f g : Bits n → Bool) (C : OCircuit n)
    (hq : OCircuit.queries C = 0) : OCircuit.mat f C = OCircuit.mat g C :=
  foldl_eq_of_not_mem_none f g C (List.count_eq_zero.mp hq) 1

private def flipBit {n : ℕ} (i : Fin n) (x : Bits n) : Bits n :=
  Function.update x i (1 - x i)

private lemma flipBit_involutive {n : ℕ} (i : Fin n) (x : Bits n) :
    flipBit i (flipBit i x) = x := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [flipBit, Function.update_self]
    generalize hxi : x j = a
    fin_cases a <;> decide
  · simp [flipBit, hj]

private lemma flipBit_coord_iff {n : ℕ} (i : Fin n) (x : Bits n) :
    (decide (flipBit i x i = 1) = true) ↔ ¬ (decide (x i = 1) = true) := by
  simp only [flipBit, Function.update_self]
  generalize hxi : x i = a
  fin_cases a <;> decide

private lemma balanced_first_bit {n : ℕ} (hn : 1 ≤ n) :
    let i0 : Fin n := ⟨0, by omega⟩
    let f : Bits n → Bool := fun x => decide (x i0 = 1)
    2 * (Finset.univ.filter (fun x : Bits n => f x = true)).card = Fintype.card (Bits n) := by
  intro i0 f
  let S : Finset (Bits n) := Finset.univ.filter (fun x : Bits n => f x = true)
  let T : Finset (Bits n) := Finset.univ.filter (fun x : Bits n => ¬ (f x = true))
  have hcardST : S.card = T.card := by
    refine Finset.card_bij (fun x _ => flipBit i0 x) ?_ ?_ ?_
    · intro x hx
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro hflip
      exact ((flipBit_coord_iff i0 x).mp hflip) hx
    · intro x _ y _ hxy
      have := congrArg (flipBit i0) hxy
      simpa [flipBit_involutive] using this
    · intro y hy
      refine ⟨flipBit i0 y, ?_, flipBit_involutive i0 y⟩
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact (flipBit_coord_iff i0 y).mpr hy
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hxS hxT
    exact hxT hxS
  have hunion : S ∪ T = Finset.univ := by
    ext x
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (f x = true)
  have htot : S.card + T.card = Fintype.card (Bits n) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  change 2 * S.card = Fintype.card (Bits n)
  omega

private lemma main_proof :
    ¬ (∃ (n : ℕ) (C : OCircuit n),
      1 ≤ n ∧
      OCircuit.queries C = 0 ∧
      (∀ b : Bool,
        Complex.normSq (Matrix.mulVec (OCircuit.mat (fun _ => b) C) (ket0 n) 0) = 1) ∧
      ∀ f : Bits n → Bool,
        2 * (Finset.univ.filter (fun x : Bits n => f x = true)).card = Fintype.card (Bits n) →
        Matrix.mulVec (OCircuit.mat f C) (ket0 n) 0 = 0) := by
  rintro ⟨n, C, hn, hq, hconst, hbal⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let f : Bits n → Bool := fun x => decide (x i0 = 1)
  have hfbal :
      2 * (Finset.univ.filter (fun x : Bits n => f x = true)).card = Fintype.card (Bits n) :=
    balanced_first_bit hn
  have hzero : Matrix.mulVec (OCircuit.mat f C) (ket0 n) 0 = 0 := hbal f hfbal
  have heq : OCircuit.mat f C = OCircuit.mat (fun _ => false) C :=
    ocircuit_mat_eq_of_queries_zero f (fun _ => false) C hq
  rw [heq] at hzero
  have hone := hconst false
  rw [hzero, map_zero] at hone
  norm_num at hone

end PEqualBQP.Outside.L_bar_8

theorem PEqualBQP.Outside.L_bar_8 :
    ¬ (∃ (n : ℕ) (C : PEqualBQP.OCircuit n),
      1 ≤ n ∧
      PEqualBQP.OCircuit.queries C = 0 ∧
      (∀ b : Bool,
        Complex.normSq
          (Matrix.mulVec (PEqualBQP.OCircuit.mat (fun _ => b) C) (PEqualBQP.ket0 n) 0) = 1) ∧
      ∀ f : PEqualBQP.Bits n → Bool,
        2 * (Finset.univ.filter (fun x : PEqualBQP.Bits n => f x = true)).card =
          Fintype.card (PEqualBQP.Bits n) →
        Matrix.mulVec (PEqualBQP.OCircuit.mat f C) (PEqualBQP.ket0 n) 0 = 0) :=
  PEqualBQP.Outside.L_bar_8.main_proof
