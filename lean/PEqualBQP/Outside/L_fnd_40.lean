import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_fnd_40
open PEqualBQP

noncomputable def Pm {n : ℕ} (a b : Bits n) : Op n :=
  Matrix.of fun x y => if x = y + a then (-1 : ℂ) ^ (∑ q : Fin n, (b q : ℕ) * (y q : ℕ)) else 0

lemma sgn_congr {n : ℕ} (f g : Fin n → ℕ) (h : ∀ q, f q % 2 = g q % 2) :
    (-1 : ℂ) ^ (∑ q, f q) = (-1 : ℂ) ^ (∑ q, g q) := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := ∑ q, g q),
    Finset.sum_nat_mod, Finset.sum_congr rfl (fun q _ => h q), ← Finset.sum_nat_mod]

lemma sgn_mul (m k : ℕ) : (-1 : ℂ) ^ m * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (m + k) := (pow_add _ _ _).symm

lemma sgn_sq (m : ℕ) : star ((-1 : ℂ) ^ m) * (-1 : ℂ) ^ m = 1 := by
  rw [star_pow, star_neg, star_one, ← pow_add, ← two_mul, pow_mul]; norm_num

lemma Pm_mul {n : ℕ} (a₁ b₁ a₂ b₂ : Bits n) :
    Pm a₁ b₁ * Pm a₂ b₂ = (-1 : ℂ) ^ (∑ q : Fin n, (b₁ q : ℕ) * (a₂ q : ℕ)) • Pm (a₁ + a₂) (b₁ + b₂) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (y + a₂)]
  · simp only [Pm, Matrix.of_apply, if_true, Matrix.smul_apply, smul_eq_mul]
    have e : y + a₂ + a₁ = y + (a₁ + a₂) := by abel
    rw [e]
    by_cases hx : x = y + (a₁ + a₂)
    · rw [if_pos hx, if_pos hx, sgn_mul, sgn_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply sgn_congr
      intro q
      simp only [Pi.add_apply]
      generalize b₁ q = p; generalize y q = r; generalize a₂ q = s; generalize b₂ q = t
      revert p r s t; decide
    · rw [if_neg hx, if_neg hx]; simp
  · intro z _ hz
    simp [Pm, hz]
  · simp

lemma Pm_zero {n : ℕ} : Pm (0 : Bits n) 0 = 1 := by
  ext x y
  simp [Pm, Matrix.one_apply]

lemma Pm_ct_mul {n : ℕ} (a₁ b₁ a₂ b₂ : Bits n) (x y : Bits n) :
    (Matrix.conjTranspose (Pm a₁ b₁) * Pm a₂ b₂) x y =
      if x + a₁ = y + a₂ then star ((-1 : ℂ) ^ (∑ q : Fin n, (b₁ q : ℕ) * (x q : ℕ))) *
        (-1 : ℂ) ^ (∑ q : Fin n, (b₂ q : ℕ) * (y q : ℕ)) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x + a₁)]
  · simp only [Matrix.conjTranspose_apply, Pm, Matrix.of_apply, if_true]
    by_cases h : x + a₁ = y + a₂
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; simp
  · intro z _ hz
    simp [Pm, hz]
  · simp


lemma sgn_sq' (m : ℕ) : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma star_sgn (m : ℕ) : star ((-1 : ℂ) ^ m) = (-1 : ℂ) ^ m := by
  rw [star_pow, star_neg, star_one]

lemma bits_add_self {n : ℕ} (x : Bits n) : x + x = 0 := by
  funext q
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize x q = r; revert r; decide

lemma fin2_add_one_one (r : Fin 2) : r + 1 + 1 = r := by
  revert r; decide

lemma flip_sign (p t r : Fin 2) (h : p ≠ t) :
    (-1 : ℂ) ^ ((p : ℕ) * ((r + 1 : Fin 2) : ℕ) + (t : ℕ) * ((r + 1 : Fin 2) : ℕ)) =
      -(-1 : ℂ) ^ ((p : ℕ) * (r : ℕ) + (t : ℕ) * (r : ℕ)) := by
  fin_cases p <;> fin_cases t <;> fin_cases r <;> simp at h ⊢

noncomputable def flipEquiv {n : ℕ} (q₀ : Fin n) : Bits n ≃ Bits n where
  toFun x := Function.update x q₀ (x q₀ + 1)
  invFun x := Function.update x q₀ (x q₀ + 1)
  left_inv x := by simp [fin2_add_one_one]
  right_inv x := by simp [fin2_add_one_one]

lemma trace_ne {n : ℕ} (b₁ b₂ : Bits n) (h : b₁ ≠ b₂) :
    ∑ x : Bits n, (-1 : ℂ) ^ (∑ q, ((b₁ q : ℕ) * (x q : ℕ) + (b₂ q : ℕ) * (x q : ℕ))) = 0 := by
  obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp h
  let f : Bits n → ℂ := fun x => (-1 : ℂ) ^ (∑ q, ((b₁ q : ℕ) * (x q : ℕ) + (b₂ q : ℕ) * (x q : ℕ)))
  have hf : ∀ x, f (flipEquiv q₀ x) = - f x := by
    intro x
    simp only [f]
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
      Fintype.prod_eq_mul_prod_compl q₀, Fintype.prod_eq_mul_prod_compl q₀]
    have hrest : ∏ i ∈ ({q₀}ᶜ : Finset (Fin n)),
        (-1 : ℂ) ^ ((b₁ i : ℕ) * ((flipEquiv q₀ x) i : ℕ) + (b₂ i : ℕ) * ((flipEquiv q₀ x) i : ℕ)) =
        ∏ i ∈ ({q₀}ᶜ : Finset (Fin n)), (-1 : ℂ) ^ ((b₁ i : ℕ) * (x i : ℕ) + (b₂ i : ℕ) * (x i : ℕ)) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hi' : i ≠ q₀ := by simpa using hi
      simp [flipEquiv, Function.update_of_ne hi']
    rw [hrest]
    have h0 : (flipEquiv q₀ x) q₀ = x q₀ + 1 := by simp [flipEquiv]
    rw [h0, flip_sign _ _ _ hq₀, neg_mul]
  have hS : ∑ x, f x = - ∑ x, f x := by
    conv_lhs => rw [← Equiv.sum_comp (flipEquiv q₀) f]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x _ => hf x)
  change ∑ x, f x = 0
  linear_combination hS / 2

end PEqualBQP.Outside.L_fnd_40

open PEqualBQP PEqualBQP.Outside.L_fnd_40

theorem PEqualBQP.Outside.L_fnd_40 : ∀ (n : ℕ), let P : PEqualBQP.Bits n → PEqualBQP.Bits n → PEqualBQP.Op n := fun a b => Matrix.of fun x y => if x = y + a then (-1 : ℂ) ^ (∑ q : Fin n, (b q : ℕ) * (y q : ℕ)) else 0; ∀ (a₁ b₁ a₂ b₂ : PEqualBQP.Bits n), P a₁ b₁ * P a₂ b₂ = (-1 : ℂ) ^ (∑ q : Fin n, (b₁ q : ℕ) * (a₂ q : ℕ)) • P (a₁ + a₂) (b₁ + b₂) ∧ P a₁ b₁ * P a₂ b₂ = (-1 : ℂ) ^ (∑ q : Fin n, ((a₁ q : ℕ) * (b₂ q : ℕ) + (b₁ q : ℕ) * (a₂ q : ℕ))) • (P a₂ b₂ * P a₁ b₁) ∧ Matrix.conjTranspose (P a₁ b₁) * P a₁ b₁ = 1 ∧ P a₁ b₁ * P a₁ b₁ = (-1 : ℂ) ^ (∑ q : Fin n, (a₁ q : ℕ) * (b₁ q : ℕ)) • 1 ∧ ∑ x : PEqualBQP.Bits n, (Matrix.conjTranspose (P a₁ b₁) * P a₂ b₂) x x = if a₁ = a₂ ∧ b₁ = b₂ then (2 : ℂ) ^ n else 0 := by
  intro n P a₁ b₁ a₂ b₂
  have hP : P = Pm := rfl
  clear_value P
  subst hP
  refine ⟨Pm_mul a₁ b₁ a₂ b₂, ?_, ?_, ?_, ?_⟩
  · rw [Pm_mul, Pm_mul, smul_smul, sgn_mul, ← Finset.sum_add_distrib, add_comm a₂ a₁, add_comm b₂ b₁]
    congr 1
    apply sgn_congr
    intro q
    generalize a₁ q = p; generalize b₁ q = r; generalize a₂ q = s; generalize b₂ q = t
    revert p r s t; decide
  · ext x y
    rw [Pm_ct_mul]
    by_cases h : x = y
    · subst h; simp [sgn_sq']
    · have h' : ¬ x + a₁ = y + a₁ := fun e => h (add_right_cancel e)
      simp [h, h', Matrix.one_apply]
  · rw [Pm_mul, bits_add_self, bits_add_self, Pm_zero]
    congr 2
    apply Finset.sum_congr rfl
    intro q _
    ring
  · simp only [Pm_ct_mul]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [if_true, star_sgn, sgn_mul, ← Finset.sum_add_distrib]
      by_cases hb : b₁ = b₂
      · subst hb
        have : ∀ x : Bits n, (-1 : ℂ) ^ (∑ q, ((b₁ q : ℕ) * (x q : ℕ) + (b₁ q : ℕ) * (x q : ℕ))) = 1 := by
          intro x
          rw [Finset.sum_add_distrib, ← sgn_mul, sgn_sq']
        simp [this, Fintype.card_fun]
      · rw [trace_ne b₁ b₂ hb]
        simp [hb]
    · have : ∀ x : Bits n, ¬ x + a₁ = x + a₂ := fun x e => ha (add_left_cancel e)
      simp [this, ha]
