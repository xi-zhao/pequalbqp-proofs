import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sep_18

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

end PEqualBQP.Outside.L_sep_18

theorem PEqualBQP.Outside.L_sep_18 : ∀ n : ℕ, let Hn : PEqualBQP.Op n := PEqualBQP.Circuit.mat ((List.finRange n).map PEqualBQP.Gate.H); Hn * PEqualBQP.phaseOracle (fun x : PEqualBQP.Bits n => decide (x ≠ 0)) * Hn = Matrix.of (fun x y : PEqualBQP.Bits n => (2 : ℂ) / ((2 ^ n : ℕ) : ℂ) - if x = y then 1 else 0) := by
  open PEqualBQP PEqualBQP.Outside.L_sep_18 in
  intro n Hn
  ext x y
  have hsum : (Hn * phaseOracle (fun x : Bits n => decide (x ≠ 0)) * Hn) x y
      = - (Hn * Hn) x y + 2 * (Hn x 0 * Hn 0 y) := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [phaseOracle, Matrix.mul_diagonal]
    have : ∀ z : Bits n, Hn x z * (if decide (z ≠ 0) = true then (-1 : ℂ) else 1) * Hn z y
        = - (Hn x z * Hn z y) + 2 * (if z = 0 then Hn x 0 * Hn 0 y else 0) := by
      intro z
      by_cases hz : z = 0
      · subst hz; simp; ring
      · simp [hz]
    rw [Finset.sum_congr rfl (fun z _ => this z), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq' Finset.univ (0 : Bits n), Finset.sum_neg_distrib]
    simp
  rw [hsum, hsq, Matrix.of_apply]
  have h0 : Hn x 0 * Hn 0 y = ((1 / 2 : ℂ)) ^ n := by
    show Circuit.mat ((List.finRange n).map Gate.H) x 0 *
      Circuit.mat ((List.finRange n).map Gate.H) 0 y = _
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
