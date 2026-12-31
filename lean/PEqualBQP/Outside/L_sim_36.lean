import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_sim_36
open PEqualBQP

lemma s2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma omega_eq : omega = ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ := by
  apply Complex.ext <;> simp [omega, Complex.div_re, Complex.div_im, Complex.normSq_ofReal]

lemma omega_sq : omega ^ 2 = Complex.I := by
  rw [omega_eq]
  apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im]
  linear_combination (1/2 : ℝ) * s2

lemma omega_four : omega ^ 4 = -1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, omega_sq, Complex.I_sq]

lemma reim (a b c d : ℤ) :
    ((a : ℂ) + (b : ℂ) * omega + (c : ℂ) * omega ^ 2 + (d : ℂ) * omega ^ 3).re
      = a + (b - d) * Real.sqrt 2 / 2 ∧
    ((a : ℂ) + (b : ℂ) * omega + (c : ℂ) * omega ^ 2 + (d : ℂ) * omega ^ 3).im
      = c + (b + d) * Real.sqrt 2 / 2 := by
  rw [omega_eq]
  constructor
  · simp [pow_succ, Complex.mul_re, Complex.mul_im]
    linear_combination (-(d:ℝ) * Real.sqrt 2 / 4) * s2
  · simp [pow_succ, Complex.mul_re, Complex.mul_im]
    linear_combination ((d:ℝ) * Real.sqrt 2 / 4 + (c:ℝ)/2) * s2


lemma nsq (a b c d : ℤ) :
    Complex.normSq ((a : ℂ) + (b : ℂ) * omega + (c : ℂ) * omega ^ 2 + (d : ℂ) * omega ^ 3)
      = ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℤ) : ℝ) + ((a * b + b * c + c * d - d * a : ℤ) : ℝ) * Real.sqrt 2 := by
  obtain ⟨hre, him⟩ := reim a b c d
  rw [Complex.normSq_apply, hre, him]
  push_cast
  linear_combination ((b:ℝ) ^ 2 / 4 + (d:ℝ) ^ 2 / 4 - (b:ℝ) * d / 2 + ((b:ℝ) + d) ^ 2 / 4) * s2

lemma part1R (a b : ℝ) : 0 ≤ a + b * Real.sqrt 2 ↔
    (0 ≤ a ∧ (0 ≤ b ∨ 2 * b ^ 2 ≤ a ^ 2)) ∨ (a < 0 ∧ 0 ≤ b ∧ a ^ 2 ≤ 2 * b ^ 2) := by
  have hs := s2
  have hpos : 0 < Real.sqrt 2 := by positivity
  constructor
  · intro h
    by_cases ha : 0 ≤ a
    · left
      refine ⟨ha, ?_⟩
      by_cases hb : 0 ≤ b
      · exact Or.inl hb
      · right
        push Not at hb
        have h1 : 0 ≤ -b * Real.sqrt 2 := by nlinarith
        nlinarith [mul_self_nonneg (a + b * Real.sqrt 2)]
    · right
      push Not at ha
      have hb : 0 ≤ b := by
        by_contra hb; push Not at hb; nlinarith
      refine ⟨ha, hb, ?_⟩
      nlinarith [mul_nonneg hb hpos.le]
  · rintro (⟨ha, hb | hb⟩ | ⟨ha, hb, hab⟩)
    · positivity
    · by_contra h
      push Not at h
      by_cases hb0 : 0 ≤ b
      · nlinarith [mul_nonneg hb0 hpos.le]
      · push Not at hb0
        have h1 : 0 < -b * Real.sqrt 2 := by nlinarith
        nlinarith [mul_pos (show 0 < -b * Real.sqrt 2 - a by linarith) (show 0 < -b * Real.sqrt 2 + a by linarith)]
    · by_contra h
      push Not at h
      have h1 : 0 ≤ b * Real.sqrt 2 := by positivity
      nlinarith [mul_pos (show 0 < -a - b * Real.sqrt 2 by linarith) (show 0 < -a + b * Real.sqrt 2 by linarith)]

lemma part1 (a b : ℤ) : 0 ≤ (a : ℝ) + (b : ℝ) * Real.sqrt 2 ↔
    (0 ≤ a ∧ (0 ≤ b ∨ 2 * b ^ 2 ≤ a ^ 2)) ∨ (a < 0 ∧ 0 ≤ b ∧ a ^ 2 ≤ 2 * b ^ 2) := by
  rw [part1R]
  norm_cast

end PEqualBQP.Outside.L_sim_36

open PEqualBQP.Outside.L_sim_36 in
theorem PEqualBQP.Outside.L_sim_36 : (∀ a b : ℤ, 0 ≤ (a : ℝ) + (b : ℝ) * Real.sqrt 2 ↔ (0 ≤ a ∧ (0 ≤ b ∨ 2 * b ^ 2 ≤ a ^ 2)) ∨ (a < 0 ∧ 0 ≤ b ∧ a ^ 2 ≤ 2 * b ^ 2)) ∧ (∀ (m : ℕ) (a b c d : Fin m → ℤ) (p q : ℤ), 0 < q → let A : ℤ := q * (∑ j : Fin m, (a j ^ 2 + b j ^ 2 + c j ^ 2 + d j ^ 2)) - p; let B : ℤ := q * (∑ j : Fin m, (a j * b j + b j * c j + c j * d j - d j * a j)); (p : ℝ) / (q : ℝ) ≤ ∑ j : Fin m, Complex.normSq ((a j : ℂ) + (b j : ℂ) * PEqualBQP.omega + (c j : ℂ) * PEqualBQP.omega ^ 2 + (d j : ℂ) * PEqualBQP.omega ^ 3) ↔ (0 ≤ A ∧ (0 ≤ B ∨ 2 * B ^ 2 ≤ A ^ 2)) ∨ (A < 0 ∧ 0 ≤ B ∧ A ^ 2 ≤ 2 * B ^ 2)) := by
  refine ⟨part1, ?_⟩
  intro m a b c d p q hq A B
  have hsum : ∑ j : Fin m, Complex.normSq ((a j : ℂ) + (b j : ℂ) * PEqualBQP.omega + (c j : ℂ) * PEqualBQP.omega ^ 2 + (d j : ℂ) * PEqualBQP.omega ^ 3)
      = ((∑ j : Fin m, (a j ^ 2 + b j ^ 2 + c j ^ 2 + d j ^ 2) : ℤ) : ℝ)
        + ((∑ j : Fin m, (a j * b j + b j * c j + c j * d j - d j * a j) : ℤ) : ℝ) * Real.sqrt 2 := by
    simp only [nsq]
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_mul]
  have hA : (A : ℝ) = (q : ℝ) * ((∑ j : Fin m, (a j ^ 2 + b j ^ 2 + c j ^ 2 + d j ^ 2) : ℤ) : ℝ) - p := by
    simp only [A]; push_cast; ring
  have hB : (B : ℝ) = (q : ℝ) * ((∑ j : Fin m, (a j * b j + b j * c j + c j * d j - d j * a j) : ℤ) : ℝ) := by
    simp only [B]; push_cast; ring
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [hsum, div_le_iff₀ hq', ← part1, hA, hB]
  constructor <;> intro h <;> nlinarith
