import PEqualBQP.Defs
import Mathlib.Tactic
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace PEqualBQP.Outside.L_sep_13

lemma qft_gen {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) (hN : 0 < N) (e : ι ≃ Fin N) :
    Matrix.of (fun x y : ι => (1 / (Real.sqrt (N : ℝ) : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((e x : ℕ) * (e y : ℕ) : ℕ) : ℂ) / (N : ℂ)))
      ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) with hζ
  have hpr : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hA : ∀ a b : ℕ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * b : ℕ) : ℂ) / (N : ℂ))
      = ζ ^ (a * b) := by
    intro a b
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  set c : ℂ := 1 / (Real.sqrt (N : ℝ) : ℂ) with hc
  have hcs : star c = c := by
    rw [hc]; simp [Complex.conj_ofReal]
  have hcc : c * c * (N : ℂ) = 1 := by
    rw [hc]
    have h1 : (Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ) = (N : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
    have h2 : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hN : (0 : ℝ) < N)).ne'
    field_simp
    rw [sq, h1]
  have hsz : star ζ * ζ = 1 := by
    have : star ζ = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))) := by
      rw [hζ]
      change (starRingEnd ℂ) (Complex.exp _) = _
      rw [← Complex.exp_conj]
      congr 1
      simp [map_div₀, Complex.conj_ofReal, Complex.conj_I]
      rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
      ring
    rw [this, hζ, ← Complex.exp_add]
    simp
  have hzN : ζ ^ N = 1 := hpr.pow_eq_one
  have hszN : (star ζ) ^ N = 1 := by rw [← star_pow, hzN, star_one]
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply, hA]
  set w : ℂ := (star ζ) ^ (e y : ℕ) * ζ ^ (e z : ℕ) with hw
  have hterm : ∀ x : ι, star (c * ζ ^ ((e x : ℕ) * (e y : ℕ))) * (c * ζ ^ ((e x : ℕ) * (e z : ℕ)))
      = c * c * w ^ (e x : ℕ) := by
    intro x
    rw [star_mul, hcs, star_pow, hw, mul_pow, ← pow_mul, ← pow_mul, mul_comm (e y : ℕ),
      mul_comm (e z : ℕ)]
    ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum]
  have hsum : ∑ x : ι, w ^ (e x : ℕ) = ∑ i ∈ Finset.range N, w ^ i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Equiv.sum_comp e (fun k : Fin N => w ^ (k : ℕ))
  rw [hsum]
  by_cases hyz : y = z
  · subst hyz
    have : w = 1 := by rw [hw, ← mul_pow, hsz, one_pow]
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), this]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact hcc
  · rw [if_neg hyz]
    have hw1 : w ≠ 1 := by
      intro h1
      apply hyz
      apply e.injective
      apply Fin.ext
      have : ζ ^ (e z : ℕ) = ζ ^ (e y : ℕ) := by
        calc ζ ^ (e z : ℕ) = (ζ ^ (e y : ℕ) * (star ζ) ^ (e y : ℕ)) * ζ ^ (e z : ℕ) := by
              rw [← mul_pow, mul_comm ζ, hsz, one_pow, one_mul]
          _ = ζ ^ (e y : ℕ) * w := by rw [hw]; ring
          _ = ζ ^ (e y : ℕ) := by rw [h1, mul_one]
      exact (hpr.pow_inj (e z).isLt (e y).isLt this).symm
    rw [geom_sum_eq hw1, hw, mul_pow, ← pow_mul, ← pow_mul, mul_comm (e y : ℕ), mul_comm (e z : ℕ),
      pow_mul, pow_mul, hszN, hzN]
    simp

end PEqualBQP.Outside.L_sep_13

theorem PEqualBQP.Outside.L_sep_13 : ∀ n : ℕ, Matrix.of (fun x y : PEqualBQP.Bits n => (1 / (Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((∑ q : Fin n, (x q : ℕ) * 2 ^ q.val) * (∑ q : Fin n, (y q : ℕ) * 2 ^ q.val) : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ))) ∈ Matrix.unitaryGroup (PEqualBQP.Bits n) ℂ := by
  intro n
  exact PEqualBQP.Outside.L_sep_13.qft_gen (2 ^ n) (by positivity) finFunctionFinEquiv
