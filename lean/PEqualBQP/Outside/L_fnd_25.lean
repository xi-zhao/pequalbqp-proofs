import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_25

-- Four integral coordinates in the eighth cyclotomic ring.
def Integral (z : ℂ) : Prop :=
  ∃ a b c d : ℤ, z = (a : ℂ) + b * omega + c * omega ^ 2 + d * omega ^ 3

private lemma sqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma sqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

private lemma phase_sq : omega ^ 2 = Complex.I := by
  rw [omega, div_pow, sqrt_sq, add_sq, Complex.I_sq]
  ring

private lemma phase_four : omega ^ 4 = -1 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, phase_sq, Complex.I_sq]

theorem izero : Integral 0 := ⟨0, 0, 0, 0, by simp⟩
theorem ione : Integral 1 := ⟨1, 0, 0, 0, by simp⟩
theorem iphase : Integral omega := ⟨0, 1, 0, 0, by simp⟩

theorem Integral.add {x y : ℂ} (hx : Integral x) (hy : Integral y) : Integral (x + y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨e, f, g, h, rfl⟩ := hy
  refine ⟨a+e, b+f, c+g, d+h, ?_⟩
  push_cast
  ring

-- Reduce all products of degree at least four via omega^4 = -1.
theorem Integral.mul {x y : ℂ} (hx : Integral x) (hy : Integral y) : Integral (x * y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨e, f, g, h, rfl⟩ := hy
  refine ⟨a*e - b*h - c*g - d*f, a*f + b*e - c*h - d*g,
    a*g + b*f + c*e - d*h, a*h + b*g + c*f + d*e, ?_⟩
  push_cast
  linear_combination ((b : ℂ)*h + c*g + d*f + (c*h + d*g)*omega + d*h*omega^2) * phase_four

theorem isum {ι : Type} [Fintype ι] (f : ι → ℂ) (hf : ∀ i, Integral (f i)) :
    Integral (∑ i, f i) := by
  apply Finset.sum_induction
  · exact fun _ _ => Integral.add
  · exact izero
  · exact fun i _ => hf i

theorem iroot : Integral (Real.sqrt 2 : ℂ) := by
  refine ⟨0, 1, 0, -1, ?_⟩
  simp [pow_succ omega 2, phase_sq]
  unfold omega
  field_simp [sqrt_ne]
  linear_combination sqrt_sq + Complex.I_sq

theorem ih (i j : Fin 2) : Integral ((Real.sqrt 2 : ℂ) * matH i j) := by
  have ineg : Integral (-1) := ⟨-1, 0, 0, 0, by simp⟩
  fin_cases i <;> fin_cases j <;>
    simp [matH, div_eq_mul_inv, ione, ineg]

open UniformLanguages

variable {w : ℕ}

theorem it (q : Fin w) (x y : Bits w) : Integral ((Gate.T q).mat x y) := by
  simp only [Gate.mat, onQubit, Matrix.of_apply]
  split
  · generalize x q = i
    generalize y q = j
    fin_cases i <;> fin_cases j <;> first | exact ione | exact izero | exact iphase
  · exact izero

theorem icx (c t : Fin w) (x y : Bits w) : Integral ((Gate.CNOT c t).mat x y) := by
  have bit (i j) : Integral (matX i j) := by
    fin_cases i <;> fin_cases j <;> first | exact ione | exact izero
  simp only [Gate.mat, controlled, Matrix.of_apply]
  split_ifs <;> first | exact ione | exact izero | exact bit _ _

theorem iket (x y : Bits w) : Integral (ket x y) := by
  unfold ket
  split <;> first | exact ione | exact izero

theorem ihad (q : Fin w) (x y : Bits w) :
    Integral ((Real.sqrt 2 : ℂ) * (Gate.H q).mat x y) := by
  simp only [Gate.mat, onQubit, Matrix.of_apply]
  split
  · exact ih _ _
  · rw [mul_zero]; exact izero

theorem iscaled (g : QGate w) (x y : Bits w) :
    Integral ((Real.sqrt 2 : ℂ) * g.mat x y) := by
  cases g with
  | H q => exact ihad q x y
  | T q => exact iroot.mul (it q x y)
  | CNOT c t => exact iroot.mul (icx c t x y)
  | rnand g => exact iroot.mul (iket (g.perm y) x)

end PEqualBQP.Outside.L_fnd_25

open PEqualBQP PEqualBQP.UniformLanguages PEqualBQP.Outside.L_fnd_25

theorem PEqualBQP.Outside.L_fnd_25 :
    ∀ (w : ℕ) (gs : List (QGate w)) (x y : Bits w), ∃ a b c d : ℤ,
      ((Real.sqrt 2 : ℂ) ^ gs.length) * runQ gs (ket x) y =
        (a : ℂ) + b * omega + c * omega ^ 2 + d * omega ^ 3 := by
  intro w gs x y
  change Integral ((Real.sqrt 2 : ℂ) ^ gs.length * runQ gs (ket x) y)
  induction gs using List.reverseRecOn generalizing y with
  | nil => simpa [runQ] using iket x y
  | append_singleton gs g ih =>
    have snoc : runQ (gs ++ [g]) (ket x) = g.mat.mulVec (runQ gs (ket x)) := by
      simp [runQ, List.foldl_append]
    rw [snoc, Matrix.mulVec, dotProduct, List.length_append, List.length_singleton, pow_succ,
      Finset.mul_sum]
    apply isum
    intro z
    rw [mul_comm ((Real.sqrt 2 : ℂ) ^ gs.length), mul_mul_mul_comm]
    exact (iscaled g y z).mul (ih z)
