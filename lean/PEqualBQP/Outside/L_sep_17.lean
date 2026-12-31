import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_sep_17
open PEqualBQP

lemma sum_bits1 (f : Bits 1 → ℂ) :
    ∑ x, f x = f (fun _ => 0) + f (fun _ => 1) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) f (fun a => f (fun _ => a))]
  · exact Fin.sum_univ_two _
  · intro x
    congr 1
    funext i
    simp [Equiv.funUnique, Subsingleton.elim i default]

lemma mulVec_bits1 (M : Op 1) (v : Amp 1) (x : Bits 1) :
    Matrix.mulVec M v x = M x (fun _ => 0) * v (fun _ => 0) + M x (fun _ => 1) * v (fun _ => 1) := by
  rw [Matrix.mulVec, dotProduct, sum_bits1]

lemma onQubit_bits1 (g : Matrix (Fin 2) (Fin 2) ℂ) (x y : Bits 1) :
    onQubit (0 : Fin 1) g x y = g (x 0) (y 0) := by
  simp [onQubit]

lemma z0_eq : ((fun _ => 0 : Bits 1)) = 0 := rfl

lemma z1_ne : ((fun _ => 1 : Bits 1)) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

lemma sqrt2_inv_sq : (↑√2 : ℂ)⁻¹ * (↑√2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

end PEqualBQP.Outside.L_sep_17

theorem PEqualBQP.Outside.L_sep_17 : let C : PEqualBQP.OCircuit 1 := [some (PEqualBQP.Gate.H 0), none, some (PEqualBQP.Gate.H 0)]; PEqualBQP.OCircuit.queries C = 1 ∧ ∀ f : PEqualBQP.Bits 1 → Bool, Complex.normSq (Matrix.mulVec (PEqualBQP.OCircuit.mat f C) (PEqualBQP.ket0 1) (fun _ => 0)) = (if f (fun _ => 0) = f (fun _ => 1) then 1 else 0) ∧ Complex.normSq (Matrix.mulVec (PEqualBQP.OCircuit.mat f C) (PEqualBQP.ket0 1) (fun _ => 1)) = (if f (fun _ => 0) = f (fun _ => 1) then 0 else 1) := by
  open PEqualBQP PEqualBQP.Outside.L_sep_17 in
  intro C
  refine ⟨rfl, fun f => ?_⟩
  simp only [C, OCircuit.mat, List.foldl_cons, List.foldl_nil, mul_one, ← Matrix.mulVec_mulVec]
  simp only [mulVec_bits1, Gate.mat, onQubit_bits1, phaseOracle, Matrix.mulVec_diagonal, matH, ket0,
    z0_eq, z1_ne]
  have h2 := sqrt2_inv_sq
  cases f (fun _ => 0) <;> cases f (fun _ => 1) <;>
    simp <;> ring_nf <;> rw [sq, h2] <;> norm_num
