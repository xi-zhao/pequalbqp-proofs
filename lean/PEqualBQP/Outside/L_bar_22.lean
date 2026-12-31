import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_bar_22.U

open PEqualBQP

private lemma sqrt2_sq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma inv_sqrt2_mul :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← sq, sqrt2_sq, one_div]

private lemma conj_omega_mul_omega : starRingEnd ℂ omega * omega = 1 := by
  have hs : starRingEnd ℂ omega = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    simp [omega, Complex.conj_ofReal, sub_eq_add_neg]
  rw [hs, omega, div_mul_div_comm, ← sq, sqrt2_sq]
  have hnum : (1 - Complex.I) * (1 + Complex.I) = 2 := by
    ring_nf
    rw [Complex.I_sq]
    norm_num
  rw [hnum]
  norm_num

private lemma matH_unitary : Matrix.conjTranspose matH * matH = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matH, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.conj_ofReal]
  · rw [inv_sqrt2_mul]; norm_num
  · ring
  · ring
  · have hneg : -1 / (Real.sqrt 2 : ℂ) * (-1 / (Real.sqrt 2 : ℂ)) =
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by ring
    rw [hneg, inv_sqrt2_mul]; norm_num

private lemma matS_unitary : Matrix.conjTranspose matS * matS = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matS, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma matSdg_unitary : Matrix.conjTranspose matSdg * matSdg = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matSdg, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma matT_unitary : Matrix.conjTranspose matT * matT = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matT, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      conj_omega_mul_omega]

private lemma matTdg_unitary : Matrix.conjTranspose matTdg * matTdg = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matTdg, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  rw [mul_comm, conj_omega_mul_omega]

private lemma matX_unitary : Matrix.conjTranspose matX * matX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma matZ_unitary : Matrix.conjTranspose matZ * matZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma sum_bits_eq_update {n : ℕ} (q : Fin n) (x : Bits n) (f : Bits n → ℂ)
    (hf : ∀ z, (¬ ∀ j, j ≠ q → z j = x j) → f z = 0) :
    ∑ z : Bits n, f z = f (Function.update x q 0) + f (Function.update x q 1) := by
  have hne : Function.update x q 0 ≠ Function.update x q 1 := by
    intro h
    have hq := congrFun h q
    simp at hq
  rw [← Finset.sum_subset (Finset.subset_univ ({Function.update x q 0, Function.update x q 1} : Finset (Bits n)))]
  · exact Finset.sum_pair hne
  · intro z _ hznot
    apply hf z
    intro hz
    have hzeq : z = Function.update x q (z q) := by
      funext j
      by_cases hj : j = q
      · subst hj; simp
      · simp [hj, hz j hj]
    have hzq : z q = 0 ∨ z q = 1 := by
      rcases z q with ⟨v, hv⟩
      match v with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
    rcases hzq with h0 | h1
    · rw [h0] at hzeq; exact hznot (by rw [hzeq]; simp)
    · rw [h1] at hzeq; exact hznot (by rw [hzeq]; simp)

private lemma onQubit_unitary {n : ℕ} (q : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (hg : Matrix.conjTranspose g * g = 1) :
    Matrix.conjTranspose (onQubit q g) * onQubit q g = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  by_cases hxy : ∀ j, j ≠ q → x j = y j
  · rw [sum_bits_eq_update q x]
    · have hx0 : ∀ j, j ≠ q → Function.update x q 0 j = x j := fun j hj => by simp [hj]
      have hx1 : ∀ j, j ≠ q → Function.update x q 1 j = x j := fun j hj => by simp [hj]
      have hy0 : ∀ j, j ≠ q → Function.update x q 0 j = y j := fun j hj => by simp [hj, hxy j hj]
      have hy1 : ∀ j, j ≠ q → Function.update x q 1 j = y j := fun j hj => by simp [hj, hxy j hj]
      simp only [onQubit, Matrix.of_apply, Function.update_self]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx0), ite_eq_left_of_eq_true _ _ (eq_true hy0),
          ite_eq_left_of_eq_true _ _ (eq_true hx1), ite_eq_left_of_eq_true _ _ (eq_true hy1)]
      have hentry := congrFun (congrFun hg (x q)) (y q)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply] at hentry
      rw [hentry]
      have hiff : x q = y q ↔ x = y := by
        constructor
        · intro hq
          funext j
          by_cases hj : j = q
          · subst hj; exact hq
          · exact hxy j hj
        · intro h; rw [h]
      simp [hiff]
    · intro z hz
      simp [onQubit, hz]
  · have hne : x ≠ y := fun h => hxy (fun j _ => by rw [h])
    simp only [hne, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hzx : ∀ j, j ≠ q → z j = x j
    · have hzy : ¬ ∀ j, j ≠ q → z j = y j := fun h =>
        hxy (fun j hj => (hzx j hj).symm.trans (h j hj))
      simp [onQubit, hzy]
    · simp [onQubit, hzx]

private lemma controlled_eq_one_self {n : ℕ} (c : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    controlled c c g = 1 := by
  ext x y
  simp [controlled, Matrix.one_apply]

private lemma controlled_unitary {n : ℕ} (c t : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (hg : Matrix.conjTranspose g * g = 1) :
    Matrix.conjTranspose (controlled c t g) * controlled c t g = 1 := by
  by_cases hct : c = t
  · subst hct
    rw [controlled_eq_one_self]
    simp
  · ext x y
    by_cases hx : x c = 0
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      have hcol : ∀ z : Bits n, controlled c t g z x = if z = x then 1 else 0 := by
        intro z
        by_cases hzc : z c = 0
        · simp [controlled, hct, hzc]
        · have hne : z ≠ x := fun h => hzc (by rw [h, hx])
          have hnot : ¬ ∀ j, j ≠ t → z j = x j := fun h => hzc ((h c hct).trans hx)
          simp [controlled, hct, hzc, hnot, hne]
      have hsum : ∑ z : Bits n, star (controlled c t g z x) * controlled c t g z y =
          controlled c t g x y := by
        rw [Finset.sum_eq_single x]
        · simp [hcol x]
        · intro z _ hzx
          simp [hcol z, hzx]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [hsum]
      simp [controlled, hct, hx]
    · have hentry := congrFun (congrFun (onQubit_unitary t g hg) x) y
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using
        (by
          calc ∑ z : Bits n, star (controlled c t g z x) * controlled c t g z y
              = ∑ z : Bits n, star (onQubit t g z x) * onQubit t g z y := by
                  apply Finset.sum_congr rfl
                  intro z _
                  by_cases hzc : z c = 0
                  · have hne : z ≠ x := fun h => hx (by rw [← h, hzc])
                    have hnot : ¬ ∀ j, j ≠ t → z j = x j := fun h => hx ((h c hct).symm.trans hzc)
                    simp [controlled, onQubit, hct, hzc, hne, hnot]
                  · simp [controlled, onQubit, hct, hzc]
            _ = (1 : Op n) x y := by
                  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using hentry)

private lemma gate_conjTranspose_mul {n : ℕ} (g : Gate n) :
    Matrix.conjTranspose g.mat * g.mat = 1 := by
  cases g with
  | H q => exact onQubit_unitary q _ matH_unitary
  | S q => exact onQubit_unitary q _ matS_unitary
  | Sdg q => exact onQubit_unitary q _ matSdg_unitary
  | T q => exact onQubit_unitary q _ matT_unitary
  | Tdg q => exact onQubit_unitary q _ matTdg_unitary
  | X q => exact onQubit_unitary q _ matX_unitary
  | Z q => exact onQubit_unitary q _ matZ_unitary
  | CNOT c t => exact controlled_unitary c t _ matX_unitary
  | CZ c t => exact controlled_unitary c t _ matZ_unitary

private lemma gate_mem_unitary {n : ℕ} (g : Gate n) :
    g.mat ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  exact gate_conjTranspose_mul g

private lemma foldl_mem_unitary {n : ℕ} (C : Circuit n) :
    ∀ U : Op n, U ∈ Matrix.unitaryGroup (Bits n) ℂ →
      C.foldl (fun V g => g.mat * V) U ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  induction C with
  | nil =>
      intro U hU
      exact hU
  | cons g rest ih =>
      intro U hU
      exact ih (g.mat * U) (mul_mem (gate_mem_unitary g) hU)


theorem circ_unitary {n : ℕ} (C : Circuit n) : Circuit.mat C ∈ Matrix.unitaryGroup (Bits n) ℂ :=
  foldl_mem_unitary C 1 (one_mem _)

end PEqualBQP.Outside.L_bar_22.U

namespace PEqualBQP.Outside.L_bar_22.I

open PEqualBQP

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


theorem fnd24 :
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

end PEqualBQP.Outside.L_bar_22.I

namespace PEqualBQP.Outside.L_bar_22

open PEqualBQP

def Q2 (x : ℝ) : Prop := ∃ u v : ℚ, x = u + v * Real.sqrt 2

lemma s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

lemma no_rat_sq (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  apply irrational_sqrt_two
  refine ⟨|q|, ?_⟩
  have : ((q : ℝ)) ^ 2 = 2 := by exact_mod_cast h
  rw [← this, Real.sqrt_sq_eq_abs]
  push_cast
  rfl

lemma indep (p q : ℚ) (h : (p : ℝ) + q * Real.sqrt 2 = 0) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq
    simp at h
    exact ⟨h, rfl⟩
  · exfalso
    apply irrational_sqrt_two
    refine ⟨-p / q, ?_⟩
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    push_cast
    field_simp
    linarith

lemma Q2.add {x y : ℝ} (hx : Q2 x) (hy : Q2 y) : Q2 (x + y) := by
  obtain ⟨a, b, rfl⟩ := hx
  obtain ⟨c, d, rfl⟩ := hy
  exact ⟨a + c, b + d, by push_cast; ring⟩

lemma Q2.mul {x y : ℝ} (hx : Q2 x) (hy : Q2 y) : Q2 (x * y) := by
  obtain ⟨a, b, rfl⟩ := hx
  obtain ⟨c, d, rfl⟩ := hy
  refine ⟨a * c + 2 * b * d, a * d + b * c, ?_⟩
  push_cast
  linear_combination (b : ℝ) * d * s2

lemma Q2.inv {x : ℝ} (hx : Q2 x) : Q2 x⁻¹ := by
  obtain ⟨a, b, rfl⟩ := hx
  by_cases h0 : (a : ℝ) + b * Real.sqrt 2 = 0
  · rw [h0, inv_zero]; exact ⟨0, 0, by simp⟩
  have hn : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
    intro hn
    by_cases hb : b = 0
    · subst hb
      have : a = 0 := by simpa using hn
      subst this
      simp at h0
    · apply no_rat_sq (a / b)
      field_simp
      linarith
  have hn' : ((a : ℝ) ^ 2 - 2 * b ^ 2) ≠ 0 := by exact_mod_cast hn
  refine ⟨a / (a ^ 2 - 2 * b ^ 2), -b / (a ^ 2 - 2 * b ^ 2), ?_⟩
  push_cast
  apply inv_eq_of_mul_eq_one_right
  have e : ((a : ℝ) + b * Real.sqrt 2) * (a / (a ^ 2 - 2 * b ^ 2) + -b / (a ^ 2 - 2 * b ^ 2) * Real.sqrt 2)
      = (a ^ 2 - b ^ 2 * (Real.sqrt 2 * Real.sqrt 2)) / (a ^ 2 - 2 * b ^ 2) := by ring
  rw [e, s2, mul_comm _ (2 : ℝ), div_self hn']

lemma Q2.div {x y : ℝ} (hx : Q2 x) (hy : Q2 y) : Q2 (x / y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.inv

lemma Q2.rat (q : ℚ) : Q2 q := ⟨q, 0, by simp⟩
lemma Q2.sqrt : Q2 (Real.sqrt 2) := ⟨0, 1, by simp⟩

lemma cos_not (h : Q2 (Real.cos (Real.pi / 8))) : False := by
  obtain ⟨u, v, huv⟩ := h
  have hc : Real.cos (Real.pi / 8) ^ 2 = 1 / 2 + Real.sqrt 2 / 4 := by
    rw [Real.cos_sq, show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]
    ring
  rw [huv] at hc
  have key : ((u ^ 2 + 2 * v ^ 2 - 1 / 2 : ℚ) : ℝ) + ((2 * u * v - 1 / 4 : ℚ) : ℝ) * Real.sqrt 2 = 0 := by
    push_cast
    linear_combination hc - (v : ℝ) ^ 2 * s2
  obtain ⟨h1, h2⟩ := indep _ _ key
  apply no_rat_sq (2 * (4 * u ^ 2 - 1))
  have h1' : u ^ 2 + 2 * v ^ 2 = 1 / 2 := by linarith
  have h2' : u * v = 1 / 8 := by linarith
  have : 32 * u ^ 4 - 16 * u ^ 2 + 1 = 0 := by
    linear_combination (32 * u ^ 2) * h1' - 64 * (u * v + 1 / 8) * h2'
  linear_combination 2 * this


lemma omega_eq : omega = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast s2
  unfold omega
  rw [div_eq_iff hn]
  push_cast
  linear_combination (-(1 : ℂ) / 2 - Complex.I / 2) * hs

lemma reim (a b c d : ℤ) :
    ((a : ℂ) + b * omega + c * omega ^ 2 + d * omega ^ 3).re = a + (b - d) * (Real.sqrt 2 / 2) ∧
    ((a : ℂ) + b * omega + c * omega ^ 2 + d * omega ^ 3).im = c + (b + d) * (Real.sqrt 2 / 2) := by
  have hw2 : omega ^ 2 = Complex.I := by
    rw [omega_eq]
    have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast s2
    push_cast
    ring_nf
    rw [Complex.I_sq]
    linear_combination (Complex.I / 2) * hs
  have hw3 : omega ^ 3 = omega * Complex.I := by rw [pow_succ, hw2, mul_comm]
  rw [hw2, hw3, omega_eq]
  constructor
  · simp
    ring
  · simp
    ring

lemma Q2_re_im (z : ℂ) (h : ∃ a b c d : ℤ, z = (a : ℂ) + b * omega + c * omega ^ 2 + d * omega ^ 3) :
    Q2 z.re ∧ Q2 z.im := by
  obtain ⟨a, b, c, d, rfl⟩ := h
  obtain ⟨h1, h2⟩ := reim a b c d
  rw [h1, h2]
  exact ⟨⟨a, (b - d) / 2, by push_cast; ring⟩, ⟨c, (b + d) / 2, by push_cast; ring⟩⟩

lemma core (α β : ℂ) (ha : Q2 α.re ∧ Q2 α.im) (hb : Q2 β.re ∧ Q2 β.im) (h0 : α ≠ 0)
    (hβ : β = α * Complex.exp (Complex.I * ((Real.pi : ℂ) / 8))) : False := by
  apply cos_not
  set ζ := Complex.exp (Complex.I * ((Real.pi : ℂ) / 8))
  have hre : ζ.re = Real.cos (Real.pi / 8) := by
    simp only [ζ, Complex.exp_re]
    simp
  have hden : α.re ^ 2 + α.im ^ 2 ≠ 0 := by
    have := (Complex.normSq_pos.2 h0).ne'
    rw [Complex.normSq_apply] at this
    rw [sq, sq]; exact this
  have key : ζ.re = (β.re * α.re + β.im * α.im) / (α.re ^ 2 + α.im ^ 2) := by
    rw [eq_div_iff hden, hβ, Complex.mul_re, Complex.mul_im]
    ring
  rw [← hre, key]
  rw [sq, sq]
  exact Q2.div ((hb.1.mul ha.1).add (hb.2.mul ha.2)) ((ha.1.mul ha.1).add (ha.2.mul ha.2))


lemma noexact (C : Circuit 4) (c : ℂ) (hC : Circuit.mat C = c • Matrix.of (fun x y : PEqualBQP.Bits 4 => (1 / 4 : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((∑ q : Fin 4, (x q : ℕ) * 2 ^ q.val) * (∑ q : Fin 4, (y q : ℕ) * 2 ^ q.val) : ℕ) : ℂ) / 16))) : False := by
  have hU := U.circ_unitary C
  let x0 : Bits 4 := fun _ => 0
  let x1 : Bits 4 := fun q => if q = 0 then 1 else 0
  have e0 : Circuit.mat C x0 x0 = c * (1 / 4) := by
    rw [hC]; simp [x0]
  have e1 : Circuit.mat C x1 x1 = c * (1 / 4) * Complex.exp (Complex.I * ((Real.pi : ℂ) / 8)) := by
    rw [hC]
    simp [x1, Fin.sum_univ_four]
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 16 = Complex.I * ((Real.pi : ℂ) / 8) by ring]
    ring
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hC
    rw [Matrix.mem_unitaryGroup_iff, hC, zero_mul] at hU
    have := congrFun (congrFun hU x0) x0
    simp at this
  obtain ⟨a0, b0, c0, d0, h0⟩ := I.fnd24 4 C x0 x0
  obtain ⟨a1, b1, c1, d1, h1⟩ := I.fnd24 4 C x1 x1
  rw [e0] at h0
  rw [e1] at h1
  have hsn : (Real.sqrt 2 : ℂ) ^ C.length ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  exact core ((Real.sqrt 2 : ℂ) ^ C.length * (c * (1 / 4)))
    ((Real.sqrt 2 : ℂ) ^ C.length * (c * (1 / 4) * Complex.exp (Complex.I * ((Real.pi : ℂ) / 8))))
    (Q2_re_im _ ⟨a0, b0, c0, d0, h0⟩) (Q2_re_im _ ⟨a1, b1, c1, d1, h1⟩)
    (mul_ne_zero hsn (mul_ne_zero hc (by norm_num))) (by ring)

end PEqualBQP.Outside.L_bar_22

theorem PEqualBQP.Outside.L_bar_22 : ¬ (∃ (C : PEqualBQP.Circuit 4) (c : ℂ), PEqualBQP.Circuit.mat C = c • Matrix.of (fun x y : PEqualBQP.Bits 4 => (1 / 4 : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((∑ q : Fin 4, (x q : ℕ) * 2 ^ q.val) * (∑ q : Fin 4, (y q : ℕ) * 2 ^ q.val) : ℕ) : ℂ) / 16))) := by
  rintro ⟨C, c, hC⟩
  exact PEqualBQP.Outside.L_bar_22.noexact C c hC
