import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_24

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

theorem iconj : Integral (star omega) := by
  refine ⟨0, 0, 0, -1, ?_⟩
  simp [pow_succ omega 2, phase_sq]
  simp [omega, div_eq_mul_inv]
  ring_nf
  rw [Complex.I_sq]
  ring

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

variable {n : ℕ}

theorem iscaled (g : Gate n) (x y : Bits n) :
    Integral ((Real.sqrt 2 : ℂ) * g.mat x y) := by
  have ineg : Integral (-1) := ⟨-1, 0, 0, 0, by simp⟩
  have ii : Integral Complex.I := ⟨0, 0, 1, 0, by simp [phase_sq]⟩
  have ini : Integral (-Complex.I) := ⟨0, 0, -1, 0, by simp [phase_sq]⟩
  have wire (q : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) (ha : ∀ i j, Integral (A i j)) :
      Integral ((Real.sqrt 2 : ℂ) * onQubit q A x y) := by
    apply iroot.mul
    simp only [onQubit, Matrix.of_apply]
    split
    · exact ha _ _
    · exact izero
  have ctrl (c t : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) (ha : ∀ i j, Integral (A i j)) :
      Integral ((Real.sqrt 2 : ℂ) * controlled c t A x y) := by
    apply iroot.mul
    simp only [controlled, Matrix.of_apply]
    split_ifs <;> first | exact ione | exact izero | exact ha _ _
  cases g with
  | H q =>
    simp only [Gate.mat, onQubit, Matrix.of_apply]
    split
    · exact ih _ _
    · rw [mul_zero]; exact izero
  | S q | Sdg q | T q | Tdg q | X q | Z q =>
    rw [Gate.mat]
    apply wire
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact ione | exact izero | exact ineg | exact ii | exact ini | exact iphase | exact iconj
  | CNOT c t | CZ c t =>
    rw [Gate.mat]
    apply ctrl
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact ione | exact izero | exact ineg

end PEqualBQP.Outside.L_fnd_24

open PEqualBQP PEqualBQP.Outside.L_fnd_24

theorem PEqualBQP.Outside.L_fnd_24 :
    ∀ (n : ℕ) (C : Circuit n) (x y : Bits n), ∃ a b c d : ℤ,
      ((Real.sqrt 2 : ℂ) ^ C.length) * C.mat x y =
        (a : ℂ) + b * omega + c * omega ^ 2 + d * omega ^ 3 := by
  intro n C x y
  change Integral ((Real.sqrt 2 : ℂ) ^ C.length * C.mat x y)
  induction C using List.reverseRecOn generalizing x with
  | nil =>
    simp only [Circuit.mat, List.foldl_nil, List.length_nil, pow_zero, one_mul, Matrix.one_apply]
    split <;> first | exact ione | exact izero
  | append_singleton C g ih =>
    have snoc : Circuit.mat (C ++ [g]) = g.mat * Circuit.mat C := by
      simp [Circuit.mat, List.foldl_append]
    rw [snoc, Matrix.mul_apply, List.length_append, List.length_singleton, pow_succ,
      Finset.mul_sum]
    apply isum
    intro z
    rw [mul_comm ((Real.sqrt 2 : ℂ) ^ C.length), mul_mul_mul_comm]
    exact (iscaled g x z).mul (ih z)
