import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_sep_30

noncomputable def ee (r s k : ℕ) : ℂ :=
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((s * k : ℕ) : ℂ) / (r : ℂ))

lemma ee_shift (r s m k : ℕ) (hr : 0 < r) :
    ee r s k = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) / (r : ℂ))) ^ m *
      ee r s ((k + m) % r) := by
  have hdiv := Nat.mod_add_div (k + m) r
  generalize (k + m) % r = j at hdiv ⊢
  generalize (k + m) / r = q at hdiv
  unfold ee
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-((s * q : ℕ) : ℤ), ?_⟩
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hc : (j : ℂ) = (k : ℂ) + m - r * q := by
    have : ((j + r * q : ℕ) : ℂ) = ((k + m : ℕ) : ℂ) := by rw [hdiv]
    push_cast at this
    linear_combination this
  push_cast
  rw [hc]
  field_simp
  ring

lemma helper (N g s r a m : ℕ) (hN : 0 < N) (hr : 0 < r)
    (hper : ∀ k, g ^ k % N = g ^ (k % r) % N) (ham : a % N = g ^ m % N) :
    Matrix.mulVec (Matrix.of (fun y z : Fin N => if y.val = (a * z.val) % N then (1 : ℂ) else 0))
      (fun z : Fin N => (1 / (Real.sqrt (r : ℝ) : ℂ)) * ∑ k : Fin r, if g ^ k.val % N = z.val then
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((s * k.val : ℕ) : ℂ) / (r : ℂ)) else 0)
    = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) / (r : ℂ))) ^ m •
      (fun z : Fin N => (1 / (Real.sqrt (r : ℝ) : ℂ)) * ∑ k : Fin r, if g ^ k.val % N = z.val then
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((s * k.val : ℕ) : ℂ) / (r : ℂ)) else 0) := by
  set c : ℂ := 1 / (Real.sqrt (r : ℝ) : ℂ)
  set lam : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) / (r : ℂ))
  change _ = lam ^ m • (fun z : Fin N => c * ∑ k : Fin r, if g ^ k.val % N = z.val then ee r s k.val else 0)
  change Matrix.mulVec _ (fun z : Fin N => c * ∑ k : Fin r, if g ^ k.val % N = z.val then ee r s k.val else 0) = _
  funext y
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  -- collapse z
  have inner : ∀ k : Fin r, (∑ z : Fin N, (if y.val = a * z.val % N then (1 : ℂ) else 0) *
      (if g ^ k.val % N = z.val then ee r s k.val else 0))
      = if y.val = g ^ ((k.val + m) % r) % N then ee r s k.val else 0 := by
    intro k
    have hz : a * (g ^ k.val % N) % N = g ^ ((k.val + m) % r) % N := by
      rw [← hper, Nat.mul_mod, ham, Nat.mod_mod, ← Nat.mul_mod, ← pow_add, add_comm]
    rw [Finset.sum_eq_single (⟨g ^ k.val % N, Nat.mod_lt _ hN⟩ : Fin N)]
    · simp only [hz]
      split_ifs <;> simp
    · intro z _ hz'
      have : g ^ k.val % N ≠ z.val := fun h => hz' (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have lhs : (∑ z : Fin N, (if y.val = a * z.val % N then (1 : ℂ) else 0) *
      (c * ∑ k : Fin r, if g ^ k.val % N = z.val then ee r s k.val else 0))
      = c * ∑ k : Fin r, if y.val = g ^ ((k.val + m) % r) % N then ee r s k.val else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← inner k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [lhs]
  let rot : Fin r → Fin r := fun k => ⟨(k.val + m) % r, Nat.mod_lt _ hr⟩
  have hrot : Function.Bijective rot := by
    rw [← Finite.injective_iff_bijective]
    intro k k' hk
    have h1 : (k.val + m) % r = (k'.val + m) % r := congrArg Fin.val hk
    have h2 : k.val % r = k'.val % r := Nat.ModEq.add_right_cancel' m h1
    rw [Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt k'.isLt] at h2
    exact Fin.ext h2
  have hsum : (∑ k : Fin r, if y.val = g ^ ((k.val + m) % r) % N then ee r s k.val else 0)
      = ∑ k : Fin r, lam ^ m * (fun j : Fin r => if g ^ j.val % N = y.val then ee r s j.val else 0) (rot k) := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [rot]
    rw [ee_shift r s m k.val hr]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  rw [hsum, ← Finset.mul_sum,
    Fintype.sum_bijective rot hrot
      (fun k => (fun j : Fin r => if g ^ j.val % N = y.val then ee r s j.val else 0) (rot k))
      (fun j : Fin r => if g ^ j.val % N = y.val then ee r s j.val else 0) (fun _ => rfl)]
  ring

end PEqualBQP.Outside.L_sep_30

theorem PEqualBQP.Outside.L_sep_30 : ∀ (N g h x s : ℕ), 2 ≤ N → Nat.Coprime g N → h % N = g ^ x % N → let r : ℕ := orderOf (g : ZMod N); let mulOp (a : ℕ) : Matrix (Fin N) (Fin N) ℂ := Matrix.of (fun y z : Fin N => if y.val = (a * z.val) % N then (1 : ℂ) else 0); let u : Fin N → ℂ := fun z => (1 / (Real.sqrt (r : ℝ) : ℂ)) * ∑ k : Fin r, if g ^ k.val % N = z.val then Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((s * k.val : ℕ) : ℂ) / (r : ℂ)) else 0; let lam : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) / (r : ℂ)); Matrix.mulVec (mulOp g) u = lam • u ∧ Matrix.mulVec (mulOp h) u = (lam ^ x) • u := by
  intro N g h x s hN hg hh r mulOp u lam
  have hN0 : 0 < N := by omega
  have : NeZero N := ⟨by omega⟩
  have hu : ((ZMod.unitOfCoprime g hg : (ZMod N)ˣ) : ZMod N) = g := ZMod.coe_unitOfCoprime g hg
  have hr : 0 < r := by
    show 0 < orderOf (g : ZMod N)
    rw [← hu, orderOf_units]
    exact orderOf_pos _
  have hper : ∀ k, g ^ k % N = g ^ (k % r) % N := by
    intro k
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    exact (pow_mod_orderOf _ _).symm
  refine ⟨?_, PEqualBQP.Outside.L_sep_30.helper N g s r h x hN0 hr hper hh⟩
  have := PEqualBQP.Outside.L_sep_30.helper N g s r g 1 hN0 hr hper (by rw [pow_one])
  rw [pow_one] at this
  exact this
