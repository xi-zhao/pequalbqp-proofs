import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_sep_22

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


theorem hshift (y x s : Bits n) :
    Circuit.mat ((List.finRange n).map Gate.H) y (fun q => x q + s q)
      = (if dot s y = true then -1 else 1) * Circuit.mat ((List.finRange n).map Gate.H) y x := by
  have e : ∀ a b c : Fin 2, matH a (b + c) = (-1 : ℂ) ^ (a.val * c.val) * matH a b := by
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [matH] <;> ring
  rw [entry, entry]
  simp only [e, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [neg_one_pow_eq_pow_mod_two]
  unfold dot
  have hc : (∑ i, (y i).val * (s i).val) = ∑ q, ((s q : ℕ) * (y q : ℕ)) :=
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [hc]
  rcases Nat.mod_two_eq_zero_or_one (∑ q, ((s q : ℕ) * (y q : ℕ))) with h | h
  · rw [h]; simp
  · rw [h]; simp

theorem hnorm (y x : Bits n) :
    Circuit.mat ((List.finRange n).map Gate.H) y x *
      (starRingEnd ℂ) (Circuit.mat ((List.finRange n).map Gate.H) y x) = ((1 / 2 : ℝ) : ℂ) ^ n := by
  rw [Complex.mul_conj, entry, map_prod]
  have e : ∀ a b : Fin 2, Complex.normSq (matH a b) = 1 / 2 := by
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    intro a b
    fin_cases a <;> fin_cases b <;> simp [matH, Complex.normSq_apply]
  simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rfl


theorem fiber (n : ℕ) (s : Bits n) (f : Bits n → Bits n) (hs : s ≠ 0)
    (hf : ∀ x₁ x₂ : Bits n, f x₁ = f x₂ ↔ x₁ = x₂ ∨ x₁ = fun q => x₂ q + s q) (x x' : Bits n) :
    (if f x = f x' then (1 : ℂ) else 0)
      = (if x = x' then 1 else 0) + (if x = (fun q => x' q + s q) then 1 else 0) := by
  by_cases h1 : x = x'
  · have h2 : x ≠ fun q => x' q + s q := by
      intro h
      apply hs
      funext q
      have := congrFun h q
      rw [h1] at this
      simpa using this
    rw [if_pos ((hf x x').2 (Or.inl h1)), if_pos h1, if_neg h2]; ring
  · by_cases h2 : x = (fun q => x' q + s q)
    · rw [if_pos ((hf x x').2 (Or.inr h2)), if_neg h1, if_pos h2]; ring
    · have h3 : f x ≠ f x' := fun h => by
        rcases (hf x x').1 h with h' | h'
        · exact h1 h'
        · exact h2 h'
      rw [if_neg h3, if_neg h1, if_neg h2]; ring

end PEqualBQP.Outside.L_sep_22

theorem PEqualBQP.Outside.L_sep_22 : ∀ (n : ℕ) (s y : PEqualBQP.Bits n) (f : PEqualBQP.Bits n → PEqualBQP.Bits n), 1 ≤ n → s ≠ 0 → (∀ x₁ x₂ : PEqualBQP.Bits n, f x₁ = f x₂ ↔ x₁ = x₂ ∨ x₁ = fun q => x₂ q + s q) → let Hn : PEqualBQP.Op n := PEqualBQP.Circuit.mat ((List.finRange n).map PEqualBQP.Gate.H); ∑ z : PEqualBQP.Bits n, Complex.normSq (Matrix.mulVec Hn (fun x : PEqualBQP.Bits n => if f x = z then 1 / (Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ) else 0) y) = if PEqualBQP.dot s y = false then (1 : ℝ) / ((2 ^ (n - 1) : ℕ) : ℝ) else 0 := by
  open PEqualBQP PEqualBQP.Outside.L_sep_22 in
  intro n s y f hn hs hf Hn
  set c : ℂ := 1 / (Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ) with hc
  set H : Bits n → ℂ := fun x => Hn y x with hH
  have hz : ∀ x x' : Bits n, ∑ z : Bits n, (H x * (if f x = z then c else 0)) *
      (starRingEnd ℂ) (H x' * (if f x' = z then c else 0))
      = (c * (starRingEnd ℂ) c) * (H x * (starRingEnd ℂ) (H x')) * (if f x = f x' then 1 else 0) := by
    intro x x'
    rw [Finset.sum_eq_single (f x)]
    · by_cases h : f x' = f x
      · rw [if_pos rfl, if_pos h, if_pos h.symm, map_mul]; ring
      · rw [if_pos rfl, if_neg h, if_neg (Ne.symm h)]; simp
    · intro z _ hz
      rw [if_neg (Ne.symm hz)]; simp
    · simp
  have LHS : (∑ z : Bits n, ((Complex.normSq (Matrix.mulVec Hn (fun x : Bits n => if f x = z then c else 0) y) : ℝ) : ℂ))
      = (c * (starRingEnd ℂ) c) * ∑ x, ∑ x', (H x * (starRingEnd ℂ) (H x')) * (if f x = f x' then 1 else 0) := by
    simp only [← Complex.mul_conj, Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    rw [hz x x']; ring
  have hcc : c * (starRingEnd ℂ) c = ((1 / 2 : ℝ) : ℂ) ^ n := by
    rw [Complex.mul_conj, hc, map_div₀, map_one, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by positivity)]
    push_cast
    rw [one_div_pow]
  have hT1 : ∀ x : Bits n, H x * (starRingEnd ℂ) (H x) = ((1 / 2 : ℝ) : ℂ) ^ n := fun x => hnorm y x
  have hT2 : ∀ x : Bits n, H (fun q => x q + s q) * (starRingEnd ℂ) (H x)
      = (if dot s y = true then -1 else 1) * ((1 / 2 : ℝ) : ℂ) ^ n := by
    intro x
    show Circuit.mat ((List.finRange n).map Gate.H) y (fun q => x q + s q) *
      (starRingEnd ℂ) (Circuit.mat ((List.finRange n).map Gate.H) y x) = _
    rw [hshift, mul_assoc]
    exact congrArg _ (hnorm y x)
  have hsum : ∑ x : Bits n, ∑ x' : Bits n, (H x * (starRingEnd ℂ) (H x')) * (if f x = f x' then 1 else 0)
      = ((1 / 2 : ℝ) : ℂ) ^ n * (2 ^ n : ℂ) * (1 + (if dot s y = true then -1 else 1)) := by
    simp only [fiber n s f hs hf, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_comm (f := fun x x' => if x = (fun q => x' q + s q) then H x * (starRingEnd ℂ) (H x') else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, hT1, hT2, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, LHS, hsum, hcc]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases hd : dot s y
  · simp
    rw [pow_succ]; field_simp; norm_num
  · simp
