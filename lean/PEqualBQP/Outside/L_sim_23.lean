import Mathlib.Tactic.FinCases
import PEqualBQP.Defs

open PEqualBQP

namespace PEqualBQP.Outside.L_sim_23

-- For a single wire, a basis string is determined by its only bit.
private lemma zero_iff (x : Bits 1) : x = 0 ↔ x 0 = 0 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    funext j
    rw [Subsingleton.elim j 0]
    exact h

private lemma sum_bits (f : Bits 1 → ℂ) : (∑ x, f x) = f 0 + f 1 := by
  let e : Fin 2 ≃ Bits 1 :=
    ⟨fun b _ => b, fun x => x 0, fun _ => rfl,
      fun x => funext fun j => congrArg x (Subsingleton.elim 0 j)⟩
  rw [← Equiv.sum_comp e f, Fin.sum_univ_two]
  rfl

private lemma on_wire (M : Matrix (Fin 2) (Fin 2) ℂ) (x y : Bits 1) :
    onQubit (0 : Fin 1) M x y = M (x 0) (y 0) := by
  simp [onQubit]

private lemma first_column (C : Circuit 1) (x : Bits 1) : C.out x = C.mat x 0 := by
  simp [Circuit.out, Matrix.mulVec, dotProduct, ket0, mul_ite]

end PEqualBQP.Outside.L_sim_23

open PEqualBQP.Outside.L_sim_23

theorem PEqualBQP.Outside.L_sim_23 :
    IsStabilizerState (fun x : Bits 1 => if x 0 = 0 then (1 : ℂ) else 0) ∧
    IsStabilizerState (fun x : Bits 1 => if x 0 = 0 then (0 : ℂ) else 1) ∧
    IsStabilizerState (fun _ : Bits 1 => (1 : ℂ) / (Real.sqrt 2 : ℂ)) ∧
    IsStabilizerState (fun x : Bits 1 => if x 0 = 0 then (1 : ℂ) / (Real.sqrt 2 : ℂ)
      else -1 / (Real.sqrt 2 : ℂ)) ∧
    IsStabilizerState (fun x : Bits 1 => if x 0 = 0 then (1 : ℂ) / (Real.sqrt 2 : ℂ)
      else Complex.I / (Real.sqrt 2 : ℂ)) ∧
    IsStabilizerState (fun x : Bits 1 => if x 0 = 0 then (1 : ℂ) / (Real.sqrt 2 : ℂ)
      else -Complex.I / (Real.sqrt 2 : ℂ)) := by
  -- In order: the two eigenstates of Z, then X, then Y.
  refine ⟨⟨[], by simp [Circuit.IsClifford], ?_⟩,
          ⟨[.X 0], by simp [Circuit.IsClifford, Gate.isT], ?_⟩,
          ⟨[.H 0], by simp [Circuit.IsClifford, Gate.isT], ?_⟩,
          ⟨[.X 0, .H 0], by simp [Circuit.IsClifford, Gate.isT], ?_⟩,
          ⟨[.H 0, .S 0], by simp [Circuit.IsClifford, Gate.isT], ?_⟩,
          ⟨[.H 0, .Sdg 0], by simp [Circuit.IsClifford, Gate.isT], ?_⟩⟩
  · funext x
    simp only [first_column, Circuit.mat, List.foldl_nil, Matrix.one_apply, zero_iff]
  all_goals
    funext x
    simp only [first_column, Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one,
      Matrix.mul_apply, sum_bits, Gate.mat, on_wire,
      Pi.zero_apply, Pi.one_apply]
    generalize x 0 = b
    fin_cases b <;> simp [matX, matH, matS, matSdg, div_eq_mul_inv]
