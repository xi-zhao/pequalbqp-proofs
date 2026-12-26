import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_bar_23

-- Real and imaginary parts of every matrix entry stay in the quadratic field.
def Quadratic (x : ℝ) : Prop := ∃ a b : ℚ, x = (a : ℝ) + b * Real.sqrt 2

theorem Quadratic.add {x y : ℝ} (hx : Quadratic x) (hy : Quadratic y) : Quadratic (x + y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  refine ⟨a+c,b+d,?_⟩
  push_cast
  ring

theorem Quadratic.neg {x : ℝ} (hx : Quadratic x) : Quadratic (-x) := by
  obtain ⟨a,b,rfl⟩ := hx
  refine ⟨-a,-b,?_⟩
  push_cast
  ring

theorem Quadratic.mul {x y : ℝ} (hx : Quadratic x) (hy : Quadratic y) : Quadratic (x * y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  refine ⟨a*c+2*b*d, a*d+b*c, ?_⟩
  push_cast
  linear_combination ((b : ℝ)*d) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

def Entry (z : ℂ) : Prop := Quadratic z.re ∧ Quadratic z.im

theorem Entry.add {z t : ℂ} (hz : Entry z) (ht : Entry t) : Entry (z + t) :=
  ⟨hz.1.add ht.1, hz.2.add ht.2⟩

theorem Entry.neg {z : ℂ} (hz : Entry z) : Entry (-z) := ⟨hz.1.neg, hz.2.neg⟩

theorem Entry.conj {z : ℂ} (hz : Entry z) : Entry (star z) := ⟨hz.1, hz.2.neg⟩

theorem Entry.mul {z t : ℂ} (hz : Entry z) (ht : Entry t) : Entry (z * t) := by
  unfold Entry
  rw [Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
  exact ⟨(hz.1.mul ht.1).add (hz.2.mul ht.2).neg,
    (hz.1.mul ht.2).add (hz.2.mul ht.1)⟩

private lemma qzero : Quadratic 0 := ⟨0,0,by simp⟩
private lemma qone : Quadratic 1 := ⟨1,0,by simp⟩
private lemma ezero : Entry 0 := ⟨qzero,qzero⟩
private lemma eone : Entry 1 := ⟨qone,qzero⟩
private lemma ei : Entry Complex.I := ⟨qzero,qone⟩

private lemma eh : Entry (1 / (Real.sqrt 2 : ℂ)) := by
  have h : Quadratic (1 / Real.sqrt 2) := by
    refine ⟨0, 1/2, ?_⟩
    push_cast
    rw [div_eq_iff (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']
    linear_combination (-1/2 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr : Entry ((1 / Real.sqrt 2 : ℝ) : ℂ) := ⟨h,qzero⟩
  simpa using hr

private lemma ew : Entry omega := by
  rw [omega, ← mul_one_div]
  exact (eone.add ei).mul eh

private lemma sum_bits (f : Bits 1 → ℂ) : (∑ x, f x) = f 0 + f 1 := by
  let e : Fin 2 ≃ Bits 1 :=
    ⟨fun b _ => b, fun x => x 0, fun _ => rfl,
      fun x => funext fun j => congrArg x (Subsingleton.elim 0 j)⟩
  rw [← Equiv.sum_comp e f, Fin.sum_univ_two]
  rfl

private lemma on_wire (q : Fin 1) (M : Matrix (Fin 2) (Fin 2) ℂ) (x y : Bits 1) :
    onQubit q M x y = M (x 0) (y 0) := by
  rw [Subsingleton.elim q 0]
  simp [onQubit]

private lemma control_self (c t : Fin 1) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    controlled c t A = 1 := by
  ext x y
  simp [controlled, Subsingleton.elim c t, Matrix.one_apply]

private lemma gate_entry (g : Gate 1) (x y : Bits 1) : Entry (g.mat x y) := by
  have eh' : Entry (-1 / (Real.sqrt 2 : ℂ)) := by rw [neg_div]; exact eh.neg
  cases g with
  | H q | S q | Sdg q | T q | Tdg q | X q | Z q =>
    rw [Gate.mat, on_wire]
    generalize x 0 = i
    generalize y 0 = j
    fin_cases i <;> fin_cases j <;>
      first | exact ezero | exact eone | exact eone.neg | exact eh | exact eh' |
        exact ei | exact ei.neg | exact ew | exact ew.conj
  | CNOT c t | CZ c t =>
    rw [Gate.mat, control_self, Matrix.one_apply]
    split <;> first | exact eone | exact ezero

theorem circuit_entry (C : Circuit 1) (x y : Bits 1) : Entry (Circuit.mat C x y) := by
  induction C using List.reverseRecOn generalizing x with
  | nil =>
    simp only [Circuit.mat, List.foldl_nil, Matrix.one_apply]
    split <;> first | exact eone | exact ezero
  | append_singleton C g ih =>
    have snoc : Circuit.mat (C ++ [g]) = g.mat * Circuit.mat C := by
      simp [Circuit.mat, List.foldl_append]
    rw [snoc, Matrix.mul_apply, sum_bits]
    exact ((gate_entry g x 0).mul (ih 0)).add ((gate_entry g x 1).mul (ih 1))

-- Unitarity removes the unknown scalar without having to divide two field elements.
private lemma gate_unitary (g : Gate 1) : g.mat ∈ unitary (Op 1) := by
  have eq_bit (x y : Bits 1) : x = y ↔ x 0 = y 0 := by
    exact ⟨fun h => congrFun h 0, fun h => funext fun j => by rw [Subsingleton.elim j 0, h]⟩
  cases g with
  | H q => exact (UniformLanguages.QGate.H q).mat_unitary
  | T q => exact (UniformLanguages.QGate.T q).mat_unitary
  | Tdg q =>
    have adj : (Gate.Tdg q).mat = star (Gate.T q).mat := by
      ext x y
      simp only [Gate.mat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, on_wire]
      generalize x 0 = i
      generalize y 0 = j
      fin_cases i <;> fin_cases j <;> simp [matTdg, matT]
    rw [adj, Matrix.mem_unitaryGroup_iff, star_star]
    exact Matrix.mem_unitaryGroup_iff'.mp (UniformLanguages.QGate.T q).mat_unitary
  | S q | Sdg q | X q | Z q =>
    rw [Matrix.mem_unitaryGroup_iff]
    ext x y
    simp only [Matrix.mul_apply, sum_bits, Gate.mat, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, on_wire, Matrix.one_apply, eq_bit, Pi.zero_apply, Pi.one_apply]
    generalize x 0 = i
    generalize y 0 = j
    fin_cases i <;> fin_cases j <;>
      simp [matS, matSdg, matX, matZ, Complex.I_mul_I]
  | CNOT c t | CZ c t =>
    rw [Gate.mat, control_self]
    exact one_mem _

theorem circuit_unitary (C : Circuit 1) : Circuit.mat C ∈ unitary (Op 1) := by
  induction C using List.reverseRecOn with
  | nil => exact one_mem _
  | append_singleton C g ih =>
    have snoc : Circuit.mat (C ++ [g]) = g.mat * Circuit.mat C := by
      simp [Circuit.mat, List.foldl_append]
    rw [snoc]
    exact mul_mem (gate_unitary g) ih

-- A rational square root of a natural number would already be a natural one.
private lemma nonsquare (n : ℕ) (hn : ¬ IsSquare n) (a : ℚ) : (a : ℝ)^2 ≠ (n : ℝ) := by
  intro e
  have rat : a ^ 2 = (n : ℚ) := by exact_mod_cast e
  apply hn
  apply Rat.isSquare_natCast_iff.mp
  exact ⟨a, rat.symm.trans (pow_two a)⟩

private lemma gap (n t : ℕ) (lo : n*n < t) (hi : t < (n+1)*(n+1)) : ¬ IsSquare t := by
  rintro ⟨m, rfl⟩
  rcases le_or_gt m n with h | h
  · exact (not_lt_of_ge (Nat.mul_le_mul h h)) lo
  · exact (not_lt_of_ge (Nat.mul_le_mul h h)) hi

private lemma sqrt_three : ¬ Quadratic (Real.sqrt 3) := by
  rintro ⟨a,b,h⟩
  have square : (a : ℝ)^2 + 2*b^2 + 2*a*b*Real.sqrt 2 = 3 := by
    have eq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [h] at eq
    linear_combination eq - (b : ℝ)^2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  by_cases ha : a = 0
  · subst a
    apply nonsquare 6 (gap 2 6 (by decide) (by decide)) (2*b)
    push_cast
    push_cast at square
    linear_combination 2 * square
  by_cases hb : b = 0
  · subst b
    apply nonsquare 3 (gap 1 3 (by decide) (by decide)) a
    simpa using square
  have den : (2 : ℝ) * a * b ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast ha)) (by exact_mod_cast hb)
  have root : Real.sqrt 2 = (((3 - a^2 - 2*b^2) / (2*a*b) : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff den]
    linear_combination square
  apply nonsquare 2 (gap 1 2 (by decide) (by decide)) ((3 - a^2 - 2*b^2) / (2*a*b))
  rw [← root]
  norm_num

private lemma angle_im :
    (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) / 3))).im = Real.sqrt 3 / 2 := by
  rw [Complex.exp_im]
  simp
  rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

end PEqualBQP.Outside.L_bar_23

open PEqualBQP PEqualBQP.Outside.L_bar_23

theorem PEqualBQP.Outside.L_bar_23 :
    ¬ (∃ (C : Circuit 1) (c : ℂ), Circuit.mat C =
      c • Matrix.diagonal (fun x : Bits 1 => if x (0 : Fin 1) = 0 then (1 : ℂ)
        else Complex.exp (Complex.I * (2 * (Real.pi : ℂ) / 3)))) := by
  rintro ⟨C, c, hc⟩
  have ne : (0 : Bits 1) ≠ 1 := by
    intro h
    exact zero_ne_one (congrFun h 0)
  have unit : c * star c = 1 := by
    have hu := congrArg (fun M : Op 1 => M 0 0) (Matrix.mem_unitaryGroup_iff.mp (circuit_unitary C))
    simpa [hc, Matrix.mul_apply, sum_bits, Matrix.star_eq_conjTranspose, ne] using hu
  have hz := (circuit_entry C 1 1).mul (circuit_entry C 0 0).conj
  have phase : Entry (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) / 3))) := by
    rw [hc] at hz
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, Pi.one_apply, Pi.zero_apply,
      ite_eq_right one_ne_zero, ite_true, smul_eq_mul, mul_one] at hz
    rw [mul_right_comm, unit, one_mul] at hz
    exact hz
  have him := phase.2
  rw [angle_im] at him
  apply sqrt_three
  have h := him.add him
  rw [show Real.sqrt 3 / 2 + Real.sqrt 3 / 2 = Real.sqrt 3 by ring] at h
  exact h
