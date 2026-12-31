import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_sep_29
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


lemma exp_eq (φ : ℝ) : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (φ : ℂ)) =
    ↑(Real.cos (2 * Real.pi * φ)) + ↑(Real.sin (2 * Real.pi * φ)) * Complex.I := by
  have : 2 * (Real.pi : ℂ) * Complex.I * (φ : ℂ) = ↑(2 * Real.pi * φ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

end PEqualBQP.Outside.L_sep_29

theorem PEqualBQP.Outside.L_sep_29 : ∀ φ : ℝ, let U : PEqualBQP.Op 1 := Matrix.diagonal (fun b : PEqualBQP.Bits 1 => if b 0 = 0 then (1 : ℂ) else Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (φ : ℂ))); let H : PEqualBQP.Op 1 := (PEqualBQP.Gate.H 0).mat; let Sdg : PEqualBQP.Op 1 := (PEqualBQP.Gate.Sdg 0).mat; let ψRe : PEqualBQP.Amp 1 := Matrix.mulVec (H * U * H) (PEqualBQP.ket0 1); let ψIm : PEqualBQP.Amp 1 := Matrix.mulVec (H * Sdg * U * H) (PEqualBQP.ket0 1); Complex.normSq (ψRe (fun _ => 0)) = (Real.cos (Real.pi * φ)) ^ 2 ∧ Complex.normSq (ψRe (fun _ => 1)) = (Real.sin (Real.pi * φ)) ^ 2 ∧ Complex.normSq (ψIm (fun _ => 0)) = (1 + Real.sin (2 * Real.pi * φ)) / 2 ∧ Complex.normSq (ψIm (fun _ => 1)) = (1 - Real.sin (2 * Real.pi * φ)) / 2 := by
  open PEqualBQP PEqualBQP.Outside.L_sep_29 in
  (
    intro φ U H Sdg ψRe ψIm
    simp only [ψRe, ψIm, U, H, Sdg, ← Matrix.mulVec_mulVec]
    have hr : ((↑√2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
    simp only [mulVec_bits1, Gate.mat, onQubit_bits1, Matrix.mulVec_diagonal, matH, matSdg, ket0,
      z0_eq, z1_ne]
    simp only [div_eq_mul_inv, one_mul]
    simp
    rw [exp_eq]
    generalize (↑√2 : ℂ)⁻¹ = r at hr ⊢
    have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * φ)
    have hc2 : Real.cos (2 * Real.pi * φ) = 2 * Real.cos (Real.pi * φ) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; ring_nf
    have hsq := Real.sin_sq_add_cos_sq (Real.pi * φ)
    generalize Real.cos (2 * Real.pi * φ) = c at hcs hc2 ⊢
    generalize Real.sin (2 * Real.pi * φ) = s at hcs ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring_nf <;> simp only [hr] <;> rw [Complex.normSq_apply] <;> simp
    · linear_combination (1/4 : ℝ) * hcs + (1/2 : ℝ) * hc2
    · linear_combination (1/4 : ℝ) * hcs - (1/2 : ℝ) * hc2 - hsq
    · linear_combination (1/4 : ℝ) * hcs
    · linear_combination (1/4 : ℝ) * hcs
  )
