import PEqualBQP.Defs
import Mathlib.Tactic
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace PEqualBQP.Outside.L_sep_31

/-- Generic geometric sum of roots of unity. -/
lemma geo (r : ℕ) (hr : 0 < r) (a b : ℕ) (ha : a < r) (hb : b < r) :
    ∑ k : Fin r, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (r : ℂ))) ^ (a * k.val) *
      (star (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (r : ℂ)))) ^ (b * k.val)
      = if a = b then (r : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (r : ℂ)) with hζ
  have hpr : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr.ne'
  have hsz : star ζ * ζ = 1 := by
    have : star ζ = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I / (r : ℂ))) := by
      rw [hζ]
      change (starRingEnd ℂ) (Complex.exp _) = _
      rw [← Complex.exp_conj]
      congr 1
      simp [map_div₀, Complex.conj_ofReal, Complex.conj_I]
      rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
      ring
    rw [this, hζ, ← Complex.exp_add]
    simp
  have hzN : ζ ^ r = 1 := hpr.pow_eq_one
  have hszN : (star ζ) ^ r = 1 := by rw [← star_pow, hzN, star_one]
  set w : ℂ := ζ ^ a * (star ζ) ^ b with hw
  have hterm : ∀ k : Fin r, ζ ^ (a * k.val) * (star ζ) ^ (b * k.val) = w ^ k.val := by
    intro k
    rw [hw, mul_pow, ← pow_mul, ← pow_mul]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Fin.sum_univ_eq_sum_range (fun k => w ^ k) r]
  by_cases hab : a = b
  · subst hab
    have : w = 1 := by rw [hw, ← mul_pow, mul_comm, hsz, one_pow]
    rw [this]
    simp
  · rw [if_neg hab]
    have hw1 : w ≠ 1 := by
      intro h1
      apply hab
      have : ζ ^ a = ζ ^ b := by
        calc ζ ^ a = ζ ^ a * ((star ζ) ^ b * ζ ^ b) := by
              rw [← mul_pow, hsz, one_pow, mul_one]
          _ = w * ζ ^ b := by rw [hw]; ring
          _ = ζ ^ b := by rw [h1, one_mul]
      exact hpr.pow_inj ha hb this
    rw [geom_sum_eq hw1, hw, mul_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b,
      pow_mul, pow_mul, hszN, hzN]
    simp

lemma ee_eq (r m : ℕ) :
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((m : ℕ) : ℂ) / (r : ℂ))
      = (star (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (r : ℂ)))) ^ m := by
  change _ = ((starRingEnd ℂ) (Complex.exp _)) ^ m
  rw [← Complex.exp_conj, ← Complex.exp_nat_mul]
  congr 1
  simp [map_div₀, Complex.conj_ofReal, Complex.conj_I]
  rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
  ring

lemma collapse (N g r : ℕ) (hN : 0 < N)
    (hinj : ∀ k j : Fin r, g ^ k.val % N = g ^ j.val % N → k = j) (k j : Fin r) (A B : ℂ) :
    ∑ z : Fin N, (if g ^ k.val % N = z.val then A else 0) * (if g ^ j.val % N = z.val then B else 0)
      = if k = j then A * B else 0 := by
  rw [Finset.sum_eq_single (⟨g ^ k.val % N, Nat.mod_lt _ hN⟩ : Fin N)]
  · by_cases hkj : k = j
    · subst hkj; simp
    · have : ¬ g ^ j.val % N = g ^ k.val % N := fun h => hkj (hinj _ _ h).symm
      simp [hkj, this]
  · intro z _ hz
    have : ¬ g ^ k.val % N = z.val := fun h => hz (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma inner (N g r : ℕ) (hN : 0 < N)
    (hinj : ∀ k j : Fin r, g ^ k.val % N = g ^ j.val % N → k = j) (a b : Fin r → ℂ) :
    ∑ z : Fin N, star (∑ k : Fin r, if g ^ k.val % N = z.val then a k else 0) *
      (∑ j : Fin r, if g ^ j.val % N = z.val then b j else 0) = ∑ k : Fin r, star (a k) * b k := by
  have hs : ∀ z : Fin N, star (∑ k : Fin r, if g ^ k.val % N = z.val then a k else 0)
      = ∑ k : Fin r, if g ^ k.val % N = z.val then star (a k) else 0 := by
    intro z
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp
  simp_rw [hs, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  simp_rw [collapse N g r hN hinj]
  simp

lemma main (N g r : ℕ) (hN : 1 < N) (hr : 0 < r)
    (hinj : ∀ k j : Fin r, g ^ k.val % N = g ^ j.val % N → k = j) :
    let u (s : Fin r) : Fin N → ℂ := fun z => (1 / (Real.sqrt (r : ℝ) : ℂ)) * ∑ k : Fin r, if g ^ k.val % N = z.val then Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((s.val * k.val : ℕ) : ℂ) / (r : ℂ)) else 0; let ket1 : Fin N → ℂ := fun z => if z.val = 1 then (1 : ℂ) else 0; (∀ s₁ s₂ : Fin r, ∑ z : Fin N, star (u s₁ z) * u s₂ z = if s₁ = s₂ then 1 else 0) ∧ (∀ z : Fin N, (1 / (Real.sqrt (r : ℝ) : ℂ)) * ∑ s : Fin r, u s z = ket1 z) ∧ (∀ s : Fin r, Complex.normSq (∑ z : Fin N, star (u s z) * ket1 z) = (1 : ℝ) / (r : ℝ)) ∧ (∑ s : Fin r, Complex.normSq (∑ z : Fin N, star (u s z) * ket1 z) = 1) := by
  intro u ket1
  have hN0 : 0 < N := by omega
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (r : ℂ)) with hζ
  set c : ℂ := 1 / (Real.sqrt (r : ℝ) : ℂ) with hc
  have hcs : star c = c := by
    rw [hc]; simp [Complex.conj_ofReal]
  have hcc : c * c * (r : ℂ) = 1 := by
    rw [hc]
    have h1 : (Real.sqrt (r : ℝ) : ℂ) * (Real.sqrt (r : ℝ) : ℂ) = (r : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg r)
    have h2 : (Real.sqrt (r : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hr : (0 : ℝ) < r)).ne'
    field_simp
    rw [sq, h1]
  have hu : ∀ s z, u s z = c * ∑ k : Fin r, if g ^ k.val % N = z.val then
      (star ζ) ^ (s.val * k.val) else 0 := by
    intro s z
    simp only [u, ee_eq]
    rfl
  -- value at |1⟩
  have h1N : 1 % N = 1 := Nat.mod_eq_of_lt hN
  let one : Fin N := ⟨1, hN⟩
  have hk0 : ∀ k : Fin r, g ^ k.val % N = 1 ↔ k = ⟨0, hr⟩ := by
    intro k
    constructor
    · intro h
      apply hinj
      simpa [h1N] using h
    · rintro rfl; simp [h1N]
  have hu1 : ∀ s, u s one = c := by
    intro s
    rw [hu]
    rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
    · simp [one, h1N]
    · intro k _ hk
      have : ¬ g ^ k.val % N = (one : Fin N).val := fun h => hk ((hk0 k).1 h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hov : ∀ s, (∑ z : Fin N, star (u s z) * ket1 z) = c := by
    intro s
    rw [Finset.sum_eq_single one]
    · simp [ket1, one, hu1, hcs]
    · intro z _ hz
      have : ¬ z.val = 1 := fun h => hz (Fin.ext h)
      simp [ket1, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hnc : Complex.normSq c = 1 / (r : ℝ) := by
    rw [hc, map_div₀, map_one, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg r)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s₁ s₂
    have : ∀ z, star (u s₁ z) * u s₂ z = c * c * (star (∑ k : Fin r, if g ^ k.val % N = z.val then
        (star ζ) ^ (s₁.val * k.val) else 0) * ∑ k : Fin r, if g ^ k.val % N = z.val then
        (star ζ) ^ (s₂.val * k.val) else 0) := by
      intro z
      rw [hu, hu, star_mul, hcs]
      ring
    rw [Finset.sum_congr rfl (fun z _ => this z), ← Finset.mul_sum, inner N g r hN0 hinj]
    have hstar : ∀ k : Fin r, star ((star ζ) ^ (s₁.val * k.val)) * (star ζ) ^ (s₂.val * k.val)
        = ζ ^ (s₁.val * k.val) * (star ζ) ^ (s₂.val * k.val) := by
      intro k; rw [star_pow, star_star]
    rw [Finset.sum_congr rfl (fun k _ => hstar k), hζ, geo r hr s₁.val s₂.val s₁.isLt s₂.isLt]
    by_cases h : s₁ = s₂
    · subst h; simp [hcc]
    · have : s₁.val ≠ s₂.val := fun h' => h (Fin.ext h')
      simp [h, this]
  · intro z
    simp_rw [hu]
    rw [← Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hin : ∀ k : Fin r, (∑ s : Fin r, if g ^ k.val % N = z.val then (star ζ) ^ (s.val * k.val) else 0)
        = if g ^ k.val % N = z.val then (if k.val = 0 then (r : ℂ) else 0) else 0 := by
      intro k
      by_cases h : g ^ k.val % N = z.val
      · have := geo r hr 0 k.val hr k.isLt
        rw [← hζ] at this
        simp only [zero_mul, pow_zero, one_mul] at this
        simp only [h, ↓reduceIte]
        rw [Finset.sum_congr rfl (fun s _ => by rw [mul_comm] :
          ∀ s ∈ (Finset.univ : Finset (Fin r)), star ζ ^ (s.val * k.val) = star ζ ^ (k.val * s.val)), this]
        by_cases hk : k.val = 0
        · simp [hk]
        · have : ¬ (0 = k.val) := fun h' => hk h'.symm
          simp [hk, this]
      · simp [h]
    rw [Finset.sum_congr rfl (fun k _ => hin k)]
    rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
    · simp only [pow_zero, h1N]
      by_cases hz : z.val = 1
      · simp [ket1, hz, hcc]
      · have : ¬ (1 = z.val) := fun h => hz h.symm
        simp [ket1, hz, this]
    · intro k _ hk
      have : k.val ≠ 0 := fun h => hk (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s
    rw [hov, hnc]
  · simp_rw [hov, hnc]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

end PEqualBQP.Outside.L_sep_31

theorem PEqualBQP.Outside.L_sep_31 : ∀ (N g : ℕ), 2 ≤ N → Nat.Coprime g N → let r : ℕ := orderOf (g : ZMod N); let u (s : Fin r) : Fin N → ℂ := fun z => (1 / (Real.sqrt (r : ℝ) : ℂ)) * ∑ k : Fin r, if g ^ k.val % N = z.val then Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((s.val * k.val : ℕ) : ℂ) / (r : ℂ)) else 0; let ket1 : Fin N → ℂ := fun z => if z.val = 1 then (1 : ℂ) else 0; (∀ s₁ s₂ : Fin r, ∑ z : Fin N, star (u s₁ z) * u s₂ z = if s₁ = s₂ then 1 else 0) ∧ (∀ z : Fin N, (1 / (Real.sqrt (r : ℝ) : ℂ)) * ∑ s : Fin r, u s z = ket1 z) ∧ (∀ s : Fin r, Complex.normSq (∑ z : Fin N, star (u s z) * ket1 z) = (1 : ℝ) / (r : ℝ)) ∧ (∑ s : Fin r, Complex.normSq (∑ z : Fin N, star (u s z) * ket1 z) = 1) := by
  intro N g hN hg r
  have : NeZero N := ⟨by omega⟩
  set U : (ZMod N)ˣ := ZMod.unitOfCoprime g hg with hU
  have hu : (U : ZMod N) = g := ZMod.coe_unitOfCoprime g hg
  have hrU : r = orderOf U := by
    show orderOf (g : ZMod N) = _
    rw [← hu, orderOf_units]
  have hr : 0 < r := by rw [hrU]; exact orderOf_pos _
  have hinj : ∀ k j : Fin r, g ^ k.val % N = g ^ j.val % N → k = j := by
    intro k j h
    have h1 : ((g ^ k.val : ℕ) : ZMod N) = ((g ^ j.val : ℕ) : ZMod N) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 h
    push_cast at h1
    rw [← hu, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val] at h1
    have h2 := pow_inj_mod.1 (Units.ext h1)
    rw [← hrU, Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt j.isLt] at h2
    exact Fin.ext h2
  exact PEqualBQP.Outside.L_sep_31.main N g r (by omega) hr hinj
