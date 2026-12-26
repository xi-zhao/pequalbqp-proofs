import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import PEqualBQP.Defs

open PEqualBQP

namespace PEqualBQP.Outside.L_fnd_33

-- The low bit of k selects the first wire, the high bit the second.
private def label : Fin 4 ≃ Bits 2 :=
  (finProdFinEquiv (m := 2) (n := 2)).symm.trans
    ((Equiv.prodComm _ _).trans (finTwoArrowEquiv (Fin 2)).symm)

private def bell (k : Fin 4) : Circuit 2 :=
  if k.val = 0 then [.H 0, .CNOT 0 1]
  else if k.val = 1 then [.X 0, .H 0, .CNOT 0 1]
  else if k.val = 2 then [.X 1, .H 0, .CNOT 0 1]
  else [.X 0, .X 1, .H 0, .CNOT 0 1]

private noncomputable def prep (k : Fin 4) : Op 2 :=
  if k.val = 0 then 1
  else if k.val = 1 then (Gate.X 0).mat
  else if k.val = 2 then (Gate.X 1).mat
  else (Gate.X 1).mat * (Gate.X 0).mat

private lemma prep_column (k : Fin 4) (x : Bits 2) :
    prep k x 0 = if x = label k then 1 else 0 := by
  have flip (a b : Fin 2) : matX a b = if a = 1 - b then 1 else 0 := by
    fin_cases a <;> fin_cases b <;> rfl
  have first (y : Bits 2) :
      (Gate.X 0 : Gate 2).mat y 0 = if y = ![1, 0] then 1 else 0 := by
    by_cases h : y 1 = 0 <;>
      simp [Gate.mat, onQubit, Fin.forall_fin_two, funext_iff, flip, h]
  fin_cases k
  · change (1 : Op 2) x 0 = if x = ![0, 0] then 1 else 0
    simp [Matrix.one_apply, funext_iff, Fin.forall_fin_two]
  · exact first x
  · change (Gate.X 1 : Gate 2).mat x 0 = if x = ![0, 1] then 1 else 0
    simp [Gate.mat, onQubit, Fin.forall_fin_two, funext_iff, flip, ite_and]
  · change ((Gate.X 1 : Gate 2).mat * (Gate.X 0 : Gate 2).mat : Op 2) x 0 =
      if x = ![1, 1] then 1 else 0
    simp only [Matrix.mul_apply, first, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp [Gate.mat, onQubit, Fin.forall_fin_two, funext_iff, flip, ite_and]

-- The same unitary follows the input bit flips in every circuit.
private noncomputable def U : Op 2 := (Gate.CNOT 0 1).mat * (Gate.H 0).mat

private lemma unitary_U : U ∈ unitary (Op 2) := by
  apply mul_mem
  · exact UniformLanguages.QGate.mat_unitary (.CNOT 0 1 : UniformLanguages.QGate 2)
  · exact UniformLanguages.QGate.mat_unitary (.H 0 : UniformLanguages.QGate 2)

private lemma column (k : Fin 4) (x : Bits 2) : (bell k).out x = U x (label k) := by
  have h : (bell k).mat = U * prep k := by
    fin_cases k <;> simp [bell, Circuit.mat, U, prep, ← mul_assoc]
  have zero_col (M : Op 2) : M.mulVec (ket0 2) x = M x 0 := by
    simp [Matrix.mulVec, dotProduct, ket0, mul_ite]
  rw [Circuit.out, h, zero_col]
  simp [Matrix.mul_apply, prep_column, mul_ite]

-- Use the inner product argument of UniformLanguages.runQ_mass for the adjoint.
private lemma mass (v : Amp 2) :
    ∑ y, Complex.normSq ((star U).mulVec v y) = ∑ y, Complex.normSq (v y) := by
  have inner (w : Amp 2) :
      ((∑ y, Complex.normSq (w y) : ℝ) : ℂ) = dotProduct (star w) w := by
    simp [dotProduct, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
  apply Complex.ofReal_injective
  rw [inner, inner, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, star_star, Matrix.mem_unitaryGroup_iff.mp unitary_U,
    Matrix.vecMul_one]

end PEqualBQP.Outside.L_fnd_33

open PEqualBQP.Outside.L_fnd_33

theorem PEqualBQP.Outside.L_fnd_33 :
    let bell : Fin 4 → Circuit 2 := fun k =>
      if k.val = 0 then [.H 0, .CNOT 0 1]
      else if k.val = 1 then [.X 0, .H 0, .CNOT 0 1]
      else if k.val = 2 then [.X 1, .H 0, .CNOT 0 1]
      else [.X 0, .X 1, .H 0, .CNOT 0 1]
    (∀ k : Fin 4, (bell k).IsClifford) ∧
    (∀ j k : Fin 4, ∑ x : Bits 2, star ((bell j).out x) * (bell k).out x =
      if j = k then 1 else 0) ∧
    (∀ x y : Bits 2, ∑ k : Fin 4, (bell k).out x * star ((bell k).out y) =
      if x = y then 1 else 0) ∧
    (∀ v : Amp 2, ∑ k : Fin 4, Complex.normSq
        (∑ x : Bits 2, star ((bell k).out x) * v x) =
      ∑ x : Bits 2, Complex.normSq (v x)) := by
  intro B
  have out (k : Fin 4) (x : Bits 2) : (B k).out x = U x (label k) := column k x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp [B, Circuit.IsClifford, Gate.isT]
  · intro j k
    simp_rw [out]
    have h := congrArg (fun M : Op 2 => M (label j) (label k))
      (Matrix.mem_unitaryGroup_iff'.mp unitary_U)
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, label.injective.eq_iff] using h
  · intro x y
    simp_rw [out]
    rw [Equiv.sum_comp label (fun z => U x z * star (U y z))]
    have h := congrArg (fun M : Op 2 => M x y) (Matrix.mem_unitaryGroup_iff.mp unitary_U)
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] using h
  · intro v
    simp_rw [out]
    rw [Equiv.sum_comp label (fun z => Complex.normSq (∑ x, star (U x z) * v x))]
    exact mass v
