import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_sep_32

noncomputable def ph (t : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

lemma ph_add (t u : ℝ) : ph (t + u) = ph t * ph u := by
  unfold ph; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ph_conj (t : ℝ) : (starRingEnd ℂ) (ph t) = ph (-t) := by
  unfold ph
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal,
    show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
  push_cast; ring

lemma ph_int (n : ℤ) : ph (n : ℝ) = 1 := by
  unfold ph
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ)) : ℂ) = n * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma ph_nat_mul (t : ℝ) (k : ℕ) : ph ((k : ℝ) * t) = ph t ^ k := by
  unfold ph
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma ph_eq_one (t : ℝ) (h : ph t = 1) : ∃ n : ℤ, t = n := by
  unfold ph at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : (t : ℂ) = (n : ℂ) := by
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by
      rw [hn]; ring
    exact mul_left_cancel₀ hpi h2
  exact_mod_cast this

lemma rootsum (r : ℕ) (hr : 0 < r) (d : ℤ) :
    ∑ s : Fin r, ph ((s.val : ℝ) * ((d : ℝ) / (r : ℝ))) = if (r : ℤ) ∣ d then (r : ℂ) else 0 := by
  set ζ := ph ((d : ℝ) / (r : ℝ)) with hζ
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [ph_nat_mul]
  rw [← hζ, Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) r]
  have hζr : ζ ^ r = 1 := by
    rw [hζ, ← ph_nat_mul, show (r : ℝ) * ((d : ℝ) / (r : ℝ)) = ((d : ℤ) : ℝ) by field_simp, ph_int]
  split_ifs with hd
  · obtain ⟨c, hc⟩ := hd
    have : ζ = 1 := by
      rw [hζ, show (d : ℝ) / (r : ℝ) = ((c : ℤ) : ℝ) by rw [hc]; push_cast; field_simp, ph_int]
    rw [this]; simp
  · have hne : ζ ≠ 1 := by
      intro h1
      obtain ⟨c, hc⟩ := ph_eq_one _ h1
      apply hd
      refine ⟨c, ?_⟩
      have : (d : ℝ) = (r : ℝ) * c := by rw [div_eq_iff hr'] at hc; rw [hc]; ring
      exact_mod_cast this
    rw [geom_sum_eq hne, hζr]; simp

lemma key (N g : ℕ) (hN : 2 ≤ N) (hg : Nat.Coprime g N) (j j' : ℕ) :
    g ^ j % N = g ^ j' % N ↔ ((orderOf (g : ZMod N) : ℕ) : ℤ) ∣ ((j' : ℤ) - j) := by
  have : NeZero N := ⟨by omega⟩
  set U : (ZMod N)ˣ := ZMod.unitOfCoprime g hg with hU
  have hu : (U : ZMod N) = g := ZMod.coe_unitOfCoprime g hg
  have hrU : orderOf (g : ZMod N) = orderOf U := by rw [← hu, orderOf_units]
  rw [← ZMod.natCast_eq_natCast_iff', hrU, ← Nat.modEq_iff_dvd, ← pow_eq_pow_iff_modEq]
  push_cast
  rw [← hu, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj]

lemma zsum (N A B : ℕ) (hA : A < N) (E E' : ℂ) :
    ∑ z : Fin N, (if A = z.val then E else 0) * (starRingEnd ℂ) (if B = z.val then E' else 0)
      = E * (starRingEnd ℂ) E' * (if A = B then 1 else 0) := by
  rw [Finset.sum_eq_single ⟨A, hA⟩]
  · by_cases h : A = B
    · simp [h]
    · have h' : B ≠ A := Ne.symm h
      simp [h, h']
  · intro z _ hz
    have : A ≠ z.val := fun h => hz (Fin.ext h.symm)
    simp [this]
  · simp

lemma parseval {ι : Type*} [Fintype ι] (N g r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (key : ∀ j j' : ℕ, g ^ j % N = g ^ j' % N ↔ (r : ℤ) ∣ ((j' : ℤ) - j)) (m : ι → ℕ) (E : ι → ℂ) :
    ∑ z : Fin N, Complex.normSq (∑ i, if g ^ (m i) % N = z.val then E i else 0)
      = (1 / (r : ℝ)) * ∑ s : Fin r,
          Complex.normSq (∑ i, E i * ph (-((s.val : ℝ) * ((m i : ℝ) / (r : ℝ))))) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  have hL : ∀ i j, ∑ z : Fin N, (if g ^ (m i) % N = z.val then E i else 0) *
      (starRingEnd ℂ) (if g ^ (m j) % N = z.val then E j else 0)
      = E i * (starRingEnd ℂ) (E j) * (if g ^ (m i) % N = g ^ (m j) % N then 1 else 0) :=
    fun i j => zsum N _ _ (Nat.mod_lt _ hN) _ _
  have hR : ∀ i j, (1 / (r : ℂ)) * ∑ s : Fin r,
      (E i * ph (-((s.val : ℝ) * ((m i : ℝ) / (r : ℝ))))) *
        (starRingEnd ℂ) (E j * ph (-((s.val : ℝ) * ((m j : ℝ) / (r : ℝ)))))
      = E i * (starRingEnd ℂ) (E j) * (if g ^ (m i) % N = g ^ (m j) % N then 1 else 0) := by
    intro i j
    have hterm : ∀ s : Fin r, (E i * ph (-((s.val : ℝ) * ((m i : ℝ) / (r : ℝ))))) *
        (starRingEnd ℂ) (E j * ph (-((s.val : ℝ) * ((m j : ℝ) / (r : ℝ)))))
        = E i * (starRingEnd ℂ) (E j) *
          ph ((s.val : ℝ) * ((((m j : ℤ) - (m i : ℤ) : ℤ) : ℝ) / (r : ℝ))) := by
      intro s
      rw [map_mul, ph_conj]
      rw [show ((s.val : ℝ) * ((((m j : ℤ) - (m i : ℤ) : ℤ) : ℝ) / (r : ℝ)))
          = -((s.val : ℝ) * ((m i : ℝ) / (r : ℝ))) + - -((s.val : ℝ) * ((m j : ℝ) / (r : ℝ))) by
        push_cast; ring, ph_add]
      ring
    rw [Finset.sum_congr rfl (fun s _ => hterm s), ← Finset.mul_sum, rootsum r hr]
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    by_cases hk : g ^ (m i) % N = g ^ (m j) % N
    · rw [if_pos ((key _ _).1 hk), if_pos hk]; field_simp
    · rw [if_neg (fun h => hk ((key _ _).2 h)), if_neg hk]; simp
  have LHS : ∑ z : Fin N, ∑ i, ∑ j, (if g ^ (m i) % N = z.val then E i else 0) *
      (starRingEnd ℂ) (if g ^ (m j) % N = z.val then E j else 0)
      = ∑ i, ∑ j, E i * (starRingEnd ℂ) (E j) * (if g ^ (m i) % N = g ^ (m j) % N then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => hL i j)
  have RHS : (1 / (r : ℂ)) * ∑ s : Fin r, ∑ i, ∑ j,
      (E i * ph (-((s.val : ℝ) * ((m i : ℝ) / (r : ℝ))))) *
        (starRingEnd ℂ) (E j * ph (-((s.val : ℝ) * ((m j : ℝ) / (r : ℝ)))))
      = ∑ i, ∑ j, E i * (starRingEnd ℂ) (E j) * (if g ^ (m i) % N = g ^ (m j) % N then 1 else 0) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.mul_sum]
    exact hR i j
  rw [LHS, RHS]


lemma ph_of_int_diff (A B : ℝ) (n : ℤ) (h : A = B + n) : ph A = ph B := by
  rw [h, ph_add, ph_int, mul_one]

lemma part1 (N g h x r Q : ℕ) (hN : 0 < N) (hr : 0 < r) (hQ : 1 ≤ Q)
    (key : ∀ j j' : ℕ, g ^ j % N = g ^ j' % N ↔ (r : ℤ) ∣ ((j' : ℤ) - j))
    (hgh : ∀ a b : ℕ, (g ^ a * h ^ b) % N = g ^ (a + x * b) % N) (y₁ y₂ : Fin Q) :
    ∑ z : Fin N, Complex.normSq ((1 / ((Q : ℂ) ^ 2)) * ∑ a : Fin Q, ∑ b : Fin Q,
      if (g ^ a.val * h ^ b.val) % N = z.val then
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((a.val * y₁.val + b.val * y₂.val : ℕ) : ℂ)) / (Q : ℂ))
      else 0)
    = (1 / (r : ℝ)) * ∑ s : Fin r,
      Complex.normSq ((1 / (Q : ℂ)) * ∑ a : Fin Q, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((a.val : ℂ) * ((y₁.val : ℂ) / (Q : ℂ) - ((s.val : ℕ) : ℂ) / (r : ℂ))))) *
      Complex.normSq ((1 / (Q : ℂ)) * ∑ a : Fin Q, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((a.val : ℂ) * ((y₂.val : ℂ) / (Q : ℂ) - (((x * s.val) % r : ℕ) : ℂ) / (r : ℂ))))) := by
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hz : ∀ z : Fin N, Complex.normSq ((1 / ((Q : ℂ) ^ 2)) * ∑ a : Fin Q, ∑ b : Fin Q,
      if (g ^ a.val * h ^ b.val) % N = z.val then
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((a.val * y₁.val + b.val * y₂.val : ℕ) : ℂ)) / (Q : ℂ))
      else 0)
      = Complex.normSq (1 / ((Q : ℂ) ^ 2)) * Complex.normSq (∑ p : Fin Q × Fin Q,
        if g ^ (p.1.val + x * p.2.val) % N = z.val then
          ph (((p.1.val * y₁.val + p.2.val * y₂.val : ℕ) : ℝ) / (Q : ℝ)) else 0) := by
    intro z
    rw [Complex.normSq_mul]
    congr 2
    rw [← Fintype.sum_prod_type']
    apply Finset.sum_congr rfl
    intro p _
    rw [hgh]
    by_cases hc : g ^ (p.1.val + x * p.2.val) % N = z.val
    · rw [if_pos hc, if_pos hc]
      unfold ph; congr 1; push_cast; ring
    · rw [if_neg hc, if_neg hc]
  rw [Finset.sum_congr rfl (fun z _ => hz z), ← Finset.mul_sum,
    parseval N g r hN hr key (fun p : Fin Q × Fin Q => p.1.val + x * p.2.val)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hfac : (∑ p : Fin Q × Fin Q, ph (((p.1.val * y₁.val + p.2.val * y₂.val : ℕ) : ℝ) / (Q : ℝ)) *
      ph (-((s.val : ℝ) * ((((p.1.val + x * p.2.val : ℕ)) : ℝ) / (r : ℝ)))))
      = (∑ a : Fin Q, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((a.val : ℂ) * ((y₁.val : ℂ) / (Q : ℂ) - ((s.val : ℕ) : ℂ) / (r : ℂ))))) *
        (∑ b : Fin Q, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((b.val : ℂ) * ((y₂.val : ℂ) / (Q : ℂ) - (((x * s.val) % r : ℕ) : ℂ) / (r : ℂ))))) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    have e1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((a.val : ℂ) * ((y₁.val : ℂ) / (Q : ℂ) - ((s.val : ℕ) : ℂ) / (r : ℂ))))
        = ph ((a.val : ℝ) * ((y₁.val : ℝ) / (Q : ℝ) - (s.val : ℝ) / (r : ℝ))) := by
      unfold ph; congr 1; push_cast; ring
    have e2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((b.val : ℂ) * ((y₂.val : ℂ) / (Q : ℂ) - (((x * s.val) % r : ℕ) : ℂ) / (r : ℂ))))
        = ph ((b.val : ℝ) * ((y₂.val : ℝ) / (Q : ℝ) - (((x * s.val) % r : ℕ) : ℝ) / (r : ℝ))) := by
      unfold ph; congr 1; push_cast; ring
    rw [e1, e2, ← ph_add, ← ph_add]
    apply ph_of_int_diff _ _ (-((b.val : ℤ) * (((x * s.val) / r : ℕ) : ℤ)))
    have hd := Nat.mod_add_div (x * s.val) r
    have hd' : (((x * s.val) % r : ℕ) : ℝ) = (x : ℝ) * (s.val : ℝ) - (r : ℝ) * (((x * s.val) / r : ℕ) : ℝ) := by
      have : ((((x * s.val) % r : ℕ) : ℝ)) + (r : ℝ) * (((x * s.val) / r : ℕ) : ℝ) = (x : ℝ) * (s.val : ℝ) := by
        exact_mod_cast hd
      linarith
    rw [hd']
    generalize (x * s.val) / r = d
    push_cast
    field_simp
    ring
  rw [hfac, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul,
    show (1 / ((Q : ℂ) ^ 2)) = (1 / (Q : ℂ)) * (1 / (Q : ℂ)) by ring, Complex.normSq_mul]
  ring


lemma kdelta (r : ℕ) (hr : 0 < r) (y : Fin r) (c : ℕ) (hc : c < r) :
    Complex.normSq ((1 / (r : ℂ)) * ∑ a : Fin r, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((a.val : ℂ) * ((y.val : ℂ) / (r : ℂ) - (c : ℂ) / (r : ℂ)))))
      = if y.val = c then 1 else 0 := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have e : ∀ a : Fin r, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((a.val : ℂ) * ((y.val : ℂ) / (r : ℂ) - (c : ℂ) / (r : ℂ))))
      = ph ((a.val : ℝ) * ((((y.val : ℤ) - (c : ℤ) : ℤ) : ℝ) / (r : ℝ))) := by
    intro a; unfold ph; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl (fun a _ => e a), rootsum r hr]
  have hiff : (r : ℤ) ∣ ((y.val : ℤ) - (c : ℤ)) ↔ y.val = c := by
    constructor
    · rintro ⟨k, hk⟩
      have hy := y.isLt
      have h1 : (y.val : ℤ) < r := by exact_mod_cast hy
      have h2 : (c : ℤ) < r := by exact_mod_cast hc
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · have : (r : ℤ) * k ≤ -r := by nlinarith
        omega
      · subst hk0; omega
      · have : (r : ℤ) ≤ (r : ℤ) * k := by nlinarith
        omega
    · intro h; rw [h]; simp
  by_cases h : y.val = c
  · rw [if_pos (hiff.2 h), if_pos h]
    have hr'' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [one_div_mul_cancel hr'', Complex.normSq_one]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
    simp

end PEqualBQP.Outside.L_sep_32

theorem PEqualBQP.Outside.L_sep_32 : ∀ (N g h x : ℕ), 2 ≤ N → Nat.Coprime g N → h % N = g ^ x % N → let r : ℕ := orderOf (g : ZMod N); let P (Q : ℕ) (y₁ y₂ : Fin Q) : ℝ := ∑ z : Fin N, Complex.normSq ((1 / ((Q : ℂ) ^ 2)) * ∑ a : Fin Q, ∑ b : Fin Q, if (g ^ a.val * h ^ b.val) % N = z.val then Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((a.val * y₁.val + b.val * y₂.val : ℕ) : ℂ)) / (Q : ℂ)) else 0); let K (Q : ℕ) (y : Fin Q) (c : ℕ) : ℝ := Complex.normSq ((1 / (Q : ℂ)) * ∑ a : Fin Q, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) * ((y.val : ℂ) / (Q : ℂ) - (c : ℂ) / (r : ℂ))))); (∀ (Q : ℕ) (y₁ y₂ : Fin Q), 1 ≤ Q → P Q y₁ y₂ = (1 / (r : ℝ)) * ∑ s : Fin r, K Q y₁ s.val * K Q y₂ ((x * s.val) % r)) ∧ (∀ y₁ y₂ : Fin r, P r y₁ y₂ = if y₂.val = (x * y₁.val) % r then (1 : ℝ) / (r : ℝ) else 0) ∧ (∀ s t : Fin r, Nat.Coprime s.val r → t.val = (x * s.val) % r → (t.val : ZMod r) * (s.val : ZMod r)⁻¹ = (x : ZMod r)) := by
  open PEqualBQP.Outside.L_sep_32 in
  intro N g h x hN hg hh r P K
  have : NeZero N := ⟨by omega⟩
  have hr : 0 < r := by
    have hu : ((ZMod.unitOfCoprime g hg : (ZMod N)ˣ) : ZMod N) = g := ZMod.coe_unitOfCoprime g hg
    show 0 < orderOf (g : ZMod N)
    rw [← hu, orderOf_units]
    exact orderOf_pos _
  have key' : ∀ j j' : ℕ, g ^ j % N = g ^ j' % N ↔ (r : ℤ) ∣ ((j' : ℤ) - j) := key N g hN hg
  have hgh : ∀ a b : ℕ, (g ^ a * h ^ b) % N = g ^ (a + x * b) % N := by
    intro a b
    rw [← ZMod.natCast_eq_natCast_iff']
    have hh' : (h : ZMod N) = (g : ZMod N) ^ x := by
      have := (ZMod.natCast_eq_natCast_iff' h (g ^ x) N).2 hh
      push_cast at this
      exact this
    push_cast
    rw [hh', pow_add, pow_mul]
  have p1 : ∀ (Q : ℕ) (y₁ y₂ : Fin Q), 1 ≤ Q →
      P Q y₁ y₂ = (1 / (r : ℝ)) * ∑ s : Fin r, K Q y₁ s.val * K Q y₂ ((x * s.val) % r) :=
    fun Q y₁ y₂ hQ => part1 N g h x r Q (by omega) hr hQ key' hgh y₁ y₂
  refine ⟨p1, ?_, ?_⟩
  · intro y₁ y₂
    rw [p1 r y₁ y₂ hr]
    have hK : ∀ (y : Fin r) (c : ℕ), c < r → K r y c = if y.val = c then 1 else 0 :=
      fun y c hc => kdelta r hr y c hc
    rw [Finset.sum_congr rfl (fun s _ => by
      rw [hK y₁ s.val s.isLt, hK y₂ ((x * s.val) % r) (Nat.mod_lt _ hr)])]
    rw [Finset.sum_eq_single y₁]
    · by_cases h2 : y₂.val = (x * y₁.val) % r
      · rw [if_pos rfl, if_pos h2, if_pos h2]; ring
      · rw [if_pos rfl, if_neg h2, if_neg h2]; ring
    · intro s _ hs
      have : y₁.val ≠ s.val := fun h' => hs (Fin.ext h').symm
      rw [if_neg this]; ring
    · simp
  · intro s t hs ht
    rw [ht, ZMod.natCast_mod, Nat.cast_mul, mul_assoc, ZMod.coe_mul_inv_eq_one _ hs, mul_one]
