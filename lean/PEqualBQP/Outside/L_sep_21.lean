import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_sep_21

open PEqualBQP

variable {n : ℕ}

noncomputable def runC (C : Circuit n) (v : Amp n) : Amp n :=
  C.foldl (fun w g => g.mat.mulVec w) v

theorem runC_eq (C : Circuit n) (v : Amp n) :
    (Circuit.mat C).mulVec v = runC C v := by
  have h (U : Op n) : (C.foldl (fun A g => g.mat * A) U).mulVec v = runC C (U.mulVec v) := by
    induction C generalizing U with
    | nil => rfl
    | cons g C ih =>
      rw [List.foldl_cons, ih, ← Matrix.mulVec_mulVec]
      rfl
  specialize h 1
  rw [Matrix.one_mulVec] at h
  exact h

theorem row (q : Fin n) (x : Bits n) (v : Amp n) :
    (Gate.H q).mat.mulVec v x =
      ∑ b : Fin 2, matH (x q) b * v (Function.update x q b) := by
  let e : Fin 2 ↪ Bits n := ⟨fun b => Function.update x q b, by
    intro b c h
    simpa using congrFun h q⟩
  change (∑ y, onQubit q matH x y * v y) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (by
    intro y _ hy
    have off : ¬ ∀ j, j ≠ q → x j = y j := by
      intro h
      apply hy
      refine Finset.mem_map.mpr ⟨y q, Finset.mem_univ _, ?_⟩
      funext j
      change Function.update x q (y q) j = y j
      by_cases hj : j = q
      · simp [hj]
      · rw [Function.update_of_ne hj, h j hj]
    simp [onQubit, off]), Finset.sum_map]
  apply Finset.sum_congr rfl
  intro b _
  have on : ∀ j, j ≠ q → x j = e b j :=
    fun _ hj => (Function.update_of_ne hj b x).symm
  have eq : e b q = b := Function.update_self ..
  simp only [onQubit, Matrix.of_apply, ite_eq_left on, eq]
  rfl

noncomputable def product (u : Fin n → Fin 2 → ℂ) : Amp n :=
  fun x => ∏ i, u i (x i)

theorem one (q : Fin n) (u v : Fin n → Fin 2 → ℂ)
    (same : ∀ j, j ≠ q → u j = v j)
    (h : ∀ b, (∑ c, matH b c * u q c) = v q b) :
    (Gate.H q).mat.mulVec (product u) = product v := by
  funext x
  let r := ∏ j ∈ Finset.univ.erase q, v j (x j)
  have split (c : Fin 2) : product u (Function.update x q c) = u q c * r := by
    unfold product
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have ne := (Finset.mem_erase.mp hj).1
    rw [same j ne, Function.update_of_ne ne]
  have last : product v x = v q (x q) * r :=
    (Finset.mul_prod_erase _ (fun i => v i (x i)) (Finset.mem_univ q)).symm
  rw [row, last]
  simp only [split, ← mul_assoc, ← Finset.sum_mul, h]

theorem partial_layer (u v : Fin n → Fin 2 → ℂ)
    (h : ∀ i b, (∑ c, matH b c * u i c) = v i b)
    (l : List (Fin n)) (hl : l.Nodup) :
    runC (l.map Gate.H) (product (fun i => if i ∈ l then u i else v i)) = product v := by
  induction l with
  | nil => simp [runC]
  | cons q l ih =>
    obtain ⟨hq, hl⟩ := List.nodup_cons.mp hl
    let before := fun i => if i ∈ q::l then u i else v i
    let after := fun i => if i ∈ l then u i else v i
    change runC (l.map Gate.H) ((Gate.H q).mat.mulVec (product before)) = product v
    rw [one q before after (by intro j hj; simp [before, after, hj])
      (by intro b; simpa [before, after, hq] using h q b)]
    exact ih hl

theorem all_layer (u v : Fin n → Fin 2 → ℂ)
    (h : ∀ i b, (∑ c, matH b c * u i c) = v i b) :
    (Circuit.mat ((List.finRange n).map Gate.H)).mulVec (product u) = product v := by
  rw [runC_eq]
  simpa only [List.mem_finRange, ite_true] using
    partial_layer u v h (List.finRange n) (List.nodup_finRange n)

def basis (s : Bits n) (q : Fin n) (b : Fin 2) : ℂ := if b = s q then 1 else 0

noncomputable def waves (s : Bits n) (q : Fin n) (b : Fin 2) : ℂ := matH b (s q)

theorem basis_eq (s : Bits n) : product (basis s) = ket s := by
  funext x
  by_cases h : x = s
  · simp [product, basis, ket, h]
  · rw [ket, ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem first (s : Bits n) :
    (Circuit.mat ((List.finRange n).map Gate.H)).mulVec (ket s) = product (waves s) := by
  rw [← basis_eq]
  apply all_layer
  intro i b
  simp [basis, waves, mul_ite]

theorem second (s : Bits n) :
    (Circuit.mat ((List.finRange n).map Gate.H)).mulVec (product (waves s)) = ket s := by
  rw [← basis_eq]
  apply all_layer
  intro i b
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  unfold waves basis
  generalize s i = a
  fin_cases a <;> fin_cases b <;>
    simp [matH, Fin.sum_univ_two] <;> field_simp <;> ring_nf <;> simp [hs]

theorem col (M : Op n) (x y : Bits n) : M.mulVec (ket y) x = M x y := by
  simp [Matrix.mulVec, dotProduct, ket]

theorem entry (x y : Bits n) :
    Circuit.mat ((List.finRange n).map Gate.H) x y = ∏ i, matH (x i) (y i) := by
  rw [← col (Circuit.mat ((List.finRange n).map Gate.H)) x y, first]
  rfl

theorem hsq (x y : Bits n) :
    (Circuit.mat ((List.finRange n).map Gate.H) * Circuit.mat ((List.finRange n).map Gate.H)) x y
      = if x = y then 1 else 0 := by
  rw [← col (Circuit.mat ((List.finRange n).map Gate.H) * Circuit.mat ((List.finRange n).map Gate.H)) x y,
    ← Matrix.mulVec_mulVec, first, second]
  rfl


theorem Dform (n : ℕ) : Circuit.mat ((List.finRange n).map Gate.H) * phaseOracle (fun x : Bits n => decide (x ≠ 0)) * Circuit.mat ((List.finRange n).map Gate.H) = Matrix.of (fun x y : Bits n => (2 : ℂ) / ((2 ^ n : ℕ) : ℂ) - if x = y then 1 else 0) := by
  ext x y
  have hsum : (Circuit.mat ((List.finRange n).map Gate.H) * phaseOracle (fun x : Bits n => decide (x ≠ 0)) * Circuit.mat ((List.finRange n).map Gate.H)) x y
      = - (Circuit.mat ((List.finRange n).map Gate.H) * Circuit.mat ((List.finRange n).map Gate.H)) x y + 2 * (Circuit.mat ((List.finRange n).map Gate.H) x 0 * Circuit.mat ((List.finRange n).map Gate.H) 0 y) := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [phaseOracle, Matrix.mul_diagonal]
    have : ∀ z : Bits n, Circuit.mat ((List.finRange n).map Gate.H) x z * (if decide (z ≠ 0) = true then (-1 : ℂ) else 1) * Circuit.mat ((List.finRange n).map Gate.H) z y
        = - (Circuit.mat ((List.finRange n).map Gate.H) x z * Circuit.mat ((List.finRange n).map Gate.H) z y) + 2 * (if z = 0 then Circuit.mat ((List.finRange n).map Gate.H) x 0 * Circuit.mat ((List.finRange n).map Gate.H) 0 y else 0) := by
      intro z
      by_cases hz : z = 0
      · subst hz; simp; ring
      · simp [hz]
    rw [Finset.sum_congr rfl (fun z _ => this z), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq' Finset.univ (0 : Bits n), Finset.sum_neg_distrib]
    simp
  rw [hsum, hsq, Matrix.of_apply]
  have h0 : Circuit.mat ((List.finRange n).map Gate.H) x 0 *
      Circuit.mat ((List.finRange n).map Gate.H) 0 y = ((1 / 2 : ℂ)) ^ n := by
    rw [entry, entry, ← Finset.prod_mul_distrib]
    have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    have e : ∀ a b : Fin 2, matH a 0 * matH 0 b = 1 / 2 := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [matH] <;> field_simp <;> simp [hs]
    have e' : ∀ i, matH (x i) ((0 : Bits n) i) * matH ((0 : Bits n) i) (y i) = 1 / 2 :=
      fun i => e _ _
    simp only [e', Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h0]
  push_cast
  rw [one_div_pow, ← mul_div_assoc, mul_one]
  ring

theorem step (M : Finset (Bits n)) (A B : ℂ) (v : Amp n)
    (hv : ∀ x, v x = if x ∈ M then A else B) (x : Bits n) :
    ((Matrix.of fun x y : Bits n => (2 : ℂ) / ((2 ^ n : ℕ) : ℂ) - if x = y then 1 else 0) *
      phaseOracle (fun x : Bits n => decide (x ∈ M))).mulVec v x
    = if x ∈ M then A + 2 * (-(M.card : ℂ) * A + (((2 ^ n : ℕ) : ℂ) - M.card) * B) / ((2 ^ n : ℕ) : ℂ)
      else 2 * (-(M.card : ℂ) * A + (((2 ^ n : ℕ) : ℂ) - M.card) * B) / ((2 ^ n : ℕ) : ℂ) - B := by
  rw [← Matrix.mulVec_mulVec]
  set u := (phaseOracle (fun x : Bits n => decide (x ∈ M))).mulVec v with hu_def
  have hu : ∀ y, u y = B + if y ∈ M then (-A - B) else 0 := by
    intro y
    simp only [hu_def, phaseOracle, Matrix.mulVec_diagonal, hv]
    by_cases hy : y ∈ M <;> simp [hy]
  have hsum : ∑ y, u y = -(M.card : ℂ) * A + (((2 ^ n : ℕ) : ℂ) - M.card) * B := by
    simp only [hu, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Finset.sum_ite_mem, Finset.univ_inter]
    simp
    ring
  have hD : (Matrix.of fun x y : Bits n => (2 : ℂ) / ((2 ^ n : ℕ) : ℂ) - if x = y then 1 else 0).mulVec u x
      = 2 / ((2 ^ n : ℕ) : ℂ) * ∑ y, u y - u x := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hD, hsum, hu x]
  by_cases hx : x ∈ M <;> simp [hx] <;> ring


theorem uniform_val (x : Bits n) :
    (Circuit.mat ((List.finRange n).map Gate.H)).mulVec (ket0 n) x
      = ((1 / Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) := by
  have hk : ket0 n = ket (0 : Bits n) := by funext y; rfl
  rw [hk, col, entry]
  have e : ∀ i, matH (x i) ((0 : Bits n) i) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    intro i
    generalize x i = a
    fin_cases a <;> simp [matH]
  simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : Real.sqrt ((2 ^ n : ℕ) : ℝ) = Real.sqrt 2 ^ n := by
    rw [show (((2 ^ n : ℕ) : ℝ)) = (Real.sqrt 2 ^ n) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]; push_cast; ring]
    exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)
  rw [h2]
  push_cast
  rw [one_div_pow]

theorem trig (p q r φ θ : ℝ) (hp : 0 < p) (hq : 0 < q) (hr0 : 0 < r) (hr : r ^ 2 = p ^ 2 + q ^ 2)
    (hs : Real.sin θ = p / r) (hc : Real.cos θ = q / r) :
    Real.sin (φ + 2 * θ) / p
        = Real.sin φ / p + 2 * (-(p ^ 2) * (Real.sin φ / p) + q ^ 2 * (Real.cos φ / q)) / r ^ 2 ∧
    Real.cos (φ + 2 * θ) / q
        = 2 * (-(p ^ 2) * (Real.sin φ / p) + q ^ 2 * (Real.cos φ / q)) / r ^ 2 - Real.cos φ / q := by
  rw [Real.sin_add, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul, hs, hc]
  constructor
  · field_simp
    linear_combination (-2 * Real.sin φ) * hr
  · field_simp
    linear_combination (0:ℝ) * hr


theorem amp (M : Finset (Bits n)) (hm0 : 0 < M.card) (hmN : M.card < 2 ^ n) (k : ℕ) (x : Bits n) :
    (((Matrix.of fun x y : Bits n => (2 : ℂ) / ((2 ^ n : ℕ) : ℂ) - if x = y then 1 else 0) *
      phaseOracle (fun x : Bits n => decide (x ∈ M))) ^ k).mulVec
        ((Circuit.mat ((List.finRange n).map Gate.H)).mulVec (ket0 n)) x
    = if x ∈ M then
        ((Real.sin ((2 * (k : ℝ) + 1) * Real.arcsin (Real.sqrt ((M.card : ℝ) / ((2 ^ n : ℕ) : ℝ))))
          / Real.sqrt (M.card : ℝ) : ℝ) : ℂ)
      else
        ((Real.cos ((2 * (k : ℝ) + 1) * Real.arcsin (Real.sqrt ((M.card : ℝ) / ((2 ^ n : ℕ) : ℝ))))
          / Real.sqrt (((2 ^ n : ℕ) : ℝ) - M.card) : ℝ) : ℂ) := by
  set m : ℝ := (M.card : ℝ) with hm
  set N : ℝ := ((2 ^ n : ℕ) : ℝ) with hN
  have hm0' : 0 < m := by rw [hm]; exact_mod_cast hm0
  have hmN' : m < N := by rw [hm, hN]; exact_mod_cast hmN
  set θ := Real.arcsin (Real.sqrt (m / N)) with hθ
  set p := Real.sqrt m with hp
  set q := Real.sqrt (N - m) with hq
  set r := Real.sqrt N with hr
  have pp : 0 < p := Real.sqrt_pos.2 hm0'
  have qp : 0 < q := Real.sqrt_pos.2 (by linarith)
  have rp : 0 < r := Real.sqrt_pos.2 (by linarith)
  have p2 : p ^ 2 = m := Real.sq_sqrt hm0'.le
  have q2 : q ^ 2 = N - m := Real.sq_sqrt (by linarith)
  have r2 : r ^ 2 = N := Real.sq_sqrt (by linarith)
  have hpqr : r ^ 2 = p ^ 2 + q ^ 2 := by rw [p2, q2, r2]; ring
  have hs : Real.sin θ = p / r := by
    rw [hθ, Real.sin_arcsin (by linarith [Real.sqrt_nonneg (m / N)])
      (Real.sqrt_le_one.2 ((div_le_one (by linarith)).2 hmN'.le)), Real.sqrt_div hm0'.le]
  have hc : Real.cos θ = q / r := by
    rw [hθ, Real.cos_arcsin, Real.sq_sqrt (div_nonneg hm0'.le (by linarith)),
      show 1 - m / N = (N - m) / N by field_simp [(by linarith : (0:ℝ) < N).ne'], Real.sqrt_div (by linarith)]
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, uniform_val]
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
    rw [← hr, hs, hc]
    split_ifs
    · congr 1; field_simp
    · congr 1; field_simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [step M _ _ _ ih x]
    obtain ⟨h1, h2⟩ := trig p q r ((2 * (k : ℝ) + 1) * θ) θ pp qp rp hpqr hs hc
    rw [p2, q2, r2] at h1 h2
    have e : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = (2 * (k : ℝ) + 1) * θ + 2 * θ := by
      push_cast; ring
    rw [e, h1, h2]
    have hc1 : (((2 ^ n : ℕ) : ℂ)) = ((N : ℝ) : ℂ) := by rw [hN]; push_cast; rfl
    have hc2 : ((M.card : ℂ)) = ((m : ℝ) : ℂ) := by rw [hm]; rfl
    rw [hc1, hc2]
    split_ifs <;> push_cast <;> ring

end PEqualBQP.Outside.L_sep_21

theorem PEqualBQP.Outside.L_sep_21 : ∀ (n k : ℕ) (M : Finset (PEqualBQP.Bits n)), 1 ≤ n → 0 < M.card → M.card < 2 ^ n → let Hn : PEqualBQP.Op n := PEqualBQP.Circuit.mat ((List.finRange n).map PEqualBQP.Gate.H); let D : PEqualBQP.Op n := Hn * PEqualBQP.phaseOracle (fun x : PEqualBQP.Bits n => decide (x ≠ 0)) * Hn; let G : PEqualBQP.Op n := D * PEqualBQP.phaseOracle (fun x : PEqualBQP.Bits n => decide (x ∈ M)); let uniform : PEqualBQP.Amp n := Matrix.mulVec Hn (PEqualBQP.ket0 n); ∑ w ∈ M, Complex.normSq (Matrix.mulVec (G ^ k) uniform w) = (Real.sin ((2 * (k : ℝ) + 1) * Real.arcsin (Real.sqrt ((M.card : ℝ) / ((2 ^ n : ℕ) : ℝ))))) ^ 2 := by
  open PEqualBQP PEqualBQP.Outside.L_sep_21 in
  intro n k M _ hm0 hmN Hn D G uniform
  have hG : G = (Matrix.of fun x y : Bits n => (2 : ℂ) / ((2 ^ n : ℕ) : ℂ) - if x = y then 1 else 0) *
      phaseOracle (fun x : Bits n => decide (x ∈ M)) := by
    show D * _ = _
    rw [show D = _ from Dform n]
  rw [hG]
  rw [Finset.sum_congr rfl (fun w hw => by rw [show uniform = (Circuit.mat ((List.finRange n).map Gate.H)).mulVec (ket0 n) from rfl, amp M hm0 hmN k w, ite_eq_left hw])]
  rw [Finset.sum_const, nsmul_eq_mul, Complex.normSq_ofReal]
  have hm0' : (0 : ℝ) < M.card := by exact_mod_cast hm0
  have hs := Real.sq_sqrt hm0'.le
  have hsp : 0 < Real.sqrt (M.card : ℝ) := Real.sqrt_pos.2 hm0'
  field_simp
  rw [hs]
  ring
