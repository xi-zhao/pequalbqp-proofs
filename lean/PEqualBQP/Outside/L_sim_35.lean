import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_sim_35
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

end PEqualBQP.Outside.L_sim_35

open PEqualBQP.Outside.L_sim_35 in
theorem PEqualBQP.Outside.L_sim_35 : ∀ (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ), let z₁ : ℂ := (a₁ : ℂ) + (b₁ : ℂ) * PEqualBQP.omega + (c₁ : ℂ) * PEqualBQP.omega ^ 2 + (d₁ : ℂ) * PEqualBQP.omega ^ 3; let z₂ : ℂ := (a₂ : ℂ) + (b₂ : ℂ) * PEqualBQP.omega + (c₂ : ℂ) * PEqualBQP.omega ^ 2 + (d₂ : ℂ) * PEqualBQP.omega ^ 3; z₁ * z₂ = ((a₁ * a₂ - b₁ * d₂ - c₁ * c₂ - d₁ * b₂ : ℤ) : ℂ) + ((a₁ * b₂ + b₁ * a₂ - c₁ * d₂ - d₁ * c₂ : ℤ) : ℂ) * PEqualBQP.omega + ((a₁ * c₂ + b₁ * b₂ + c₁ * a₂ - d₁ * d₂ : ℤ) : ℂ) * PEqualBQP.omega ^ 2 + ((a₁ * d₂ + b₁ * c₂ + c₁ * b₂ + d₁ * a₂ : ℤ) : ℂ) * PEqualBQP.omega ^ 3 ∧ star z₁ = (a₁ : ℂ) + ((-d₁ : ℤ) : ℂ) * PEqualBQP.omega + ((-c₁ : ℤ) : ℂ) * PEqualBQP.omega ^ 2 + ((-b₁ : ℤ) : ℂ) * PEqualBQP.omega ^ 3 ∧ Complex.normSq z₁ = ((a₁ ^ 2 + b₁ ^ 2 + c₁ ^ 2 + d₁ ^ 2 : ℤ) : ℝ) + ((a₁ * b₁ + b₁ * c₁ + c₁ * d₁ - d₁ * a₁ : ℤ) : ℝ) * Real.sqrt 2 ∧ (z₁.im = 0 ↔ c₁ = 0 ∧ b₁ + d₁ = 0) ∧ (z₁.im = 0 → z₁ = (a₁ : ℂ) + (b₁ : ℂ) * (Real.sqrt 2 : ℂ)) := by
  intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ z₁ z₂
  obtain ⟨hre, him⟩ := reim a₁ b₁ c₁ d₁
  have hs := s2
  have hsnz : Real.sqrt 2 ≠ 0 := by positivity
  have imiff : z₁.im = 0 ↔ c₁ = 0 ∧ b₁ + d₁ = 0 := by
    rw [him]
    constructor
    · intro h
      have h2 : (2 * c₁ : ℝ) + ((b₁ + d₁ : ℤ) : ℝ) * Real.sqrt 2 = 0 := by
        push_cast; linear_combination 2 * h
      by_cases hbd : b₁ + d₁ = 0
      · rw [hbd] at h2
        refine ⟨?_, hbd⟩
        have : (c₁ : ℝ) = 0 := by push_cast at h2; linarith
        exact_mod_cast this
      · exfalso
        have hbd' : ((b₁ + d₁ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hbd
        have hq : Real.sqrt 2 = (((-2 * c₁ : ℤ) : ℚ) / ((b₁ + d₁ : ℤ) : ℚ) : ℚ) := by
          push_cast
          push_cast at hbd'
          field_simp
          push_cast at h2
          linear_combination h2
        exact irrational_sqrt_two.ne_rat _ hq
    · rintro ⟨hc, hbd⟩
      have : (b₁ : ℝ) + d₁ = 0 := by exact_mod_cast hbd
      rw [hc]; push_cast
      linear_combination (Real.sqrt 2 / 2) * this
  refine ⟨?_, ?_, ?_, imiff, ?_⟩
  · simp only [z₁, z₂]
    push_cast
    linear_combination ((b₁ * d₂ + c₁ * c₂ + d₁ * b₂ : ℂ) + (c₁ * d₂ + d₁ * c₂ : ℂ) * omega
      + (d₁ * d₂ : ℂ) * omega ^ 2) * omega_four
  · obtain ⟨hre', him'⟩ := reim a₁ (-d₁) (-c₁) (-b₁)
    apply Complex.ext
    · rw [Complex.star_def, Complex.conj_re, hre, hre']
      push_cast; ring
    · rw [Complex.star_def, Complex.conj_im, him, him']
      push_cast; ring
  · rw [Complex.normSq_apply, hre, him]
    push_cast
    linear_combination ((b₁:ℝ) ^ 2 / 4 + (d₁:ℝ) ^ 2 / 4 - (b₁:ℝ) * d₁ / 2
      + (c₁:ℝ) ^ 2 * 0 + ((b₁:ℝ) + d₁) ^ 2 / 4) * hs
  · intro h
    obtain ⟨hc, hbd⟩ := imiff.mp h
    have hd : d₁ = -b₁ := by omega
    apply Complex.ext
    · rw [hre]; subst hd; simp; ring
    · rw [h]; simp
