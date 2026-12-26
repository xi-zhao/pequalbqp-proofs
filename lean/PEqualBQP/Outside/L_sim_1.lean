import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sim_1

-- Evaluate a two-qubit matrix product in the order 00, 01, 10, 11.
private lemma sum_four (f : Bits 2 → ℂ) :
    (∑ z, f z) = (f ![0, 0] + f ![0, 1]) + (f ![1, 0] + f ![1, 1]) := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm f, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

-- Only the first column is needed because both circuits start in |00⟩.
private lemma bell_column (a b : Fin 2) :
    ((Gate.CNOT 0 1 : Gate 2).mat * (Gate.H 0 : Gate 2).mat : Op 2) ![a, b] 0 =
      if a = b then 1 / (Real.sqrt 2 : ℂ) else 0 := by
  rw [Matrix.mul_apply, sum_four]
  fin_cases a <;> fin_cases b <;>
    simp [Gate.mat, controlled, onQubit, matX, matH, funext_iff, Fin.forall_fin_two]

private lemma after_bell (g : Gate 2) (x : Bits 2) :
    Circuit.out [.H 0, .CNOT 0 1, g] x =
      (g.mat x ![0, 0] + g.mat x ![1, 1]) / (Real.sqrt 2 : ℂ) := by
  have col (U : Op 2) : U.mulVec (ket0 2) x = U x 0 := by
    simp [Matrix.mulVec, dotProduct, ket0, mul_ite]
  rw [Circuit.out, col]
  simp only [Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one]
  rw [Matrix.mul_apply, sum_four]
  simp [bell_column, div_eq_mul_inv, add_mul]

private lemma phase_sq : omega ^ 2 = Complex.I := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [omega, div_pow, h, add_sq, Complex.I_sq]
  ring

-- S on qubit 0 supplies the even-sector phase. X on qubit 0 produces
-- the odd sector. This is the parity decomposition from the unit sketch.
def branch (j : Fin 2) : Circuit 2 :=
  [.H 0, .CNOT 0 1, if j = 0 then .S 0 else .X 0]

theorem stabilizer (j : Fin 2) : IsStabilizerState (branch j).out := by
  refine ⟨branch j, ?_, rfl⟩
  fin_cases j <;> simp [branch, Circuit.IsClifford, Gate.isT]

theorem expansion :
    magicT 2 = ∑ j : Fin 2, (omega ^ (j : ℕ) / (Real.sqrt 2 : ℂ)) • (branch j).out := by
  rw [Fin.sum_univ_two]
  funext x
  simp only [magicT, weight, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, branch, after_bell]
  simp [Gate.mat, onQubit, Fin.forall_fin_two]
  generalize x 0 = a
  generalize x 1 = b
  fin_cases a <;> fin_cases b <;>
    norm_num [matS, matX, phase_sq, div_eq_mul_inv] <;> ring

end PEqualBQP.Outside.L_sim_1

open PEqualBQP.Outside.L_sim_1

theorem PEqualBQP.Outside.L_sim_1 : PEqualBQP.StabRankLE (PEqualBQP.magicT 2) 2 := by
  exact ⟨fun j => PEqualBQP.omega ^ (j : ℕ) / (Real.sqrt 2 : ℂ),
    fun j => (branch j).out, stabilizer, expansion⟩
