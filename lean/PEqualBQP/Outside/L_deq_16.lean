import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_deq_16

open PEqualBQP

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma sum_onQubit {n : ℕ} (q : Fin n) (f : Bits n → ℂ) (x : Bits n)
    (hf : ∀ z, ¬ (∀ j, j ≠ q → x j = z j) → f z = 0) :
    ∑ z : Bits n, f z = f (Function.update x q 0) + f (Function.update x q 1) := by
  let z0 : Bits n := Function.update x q 0
  let z1 : Bits n := Function.update x q 1
  have hne : z0 ≠ z1 := by
    intro h
    have hq := congrFun h q
    simp [z0, z1] at hq
  rw [← Finset.sum_subset (Finset.subset_univ ({z0, z1} : Finset (Bits n)))]
  · exact Finset.sum_pair hne
  · intro z _ hz
    apply hf z
    intro hall
    apply hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases fin2_cases (z q) with hq | hq
    · left
      funext j
      by_cases hj : j = q
      · subst hj; simp [z0, hq]
      · simp [z0, hj, (hall j hj).symm]
    · right
      funext j
      by_cases hj : j = q
      · subst hj; simp [z1, hq]
      · simp [z1, hj, (hall j hj).symm]

private lemma onQubit_mul_apply {n : ℕ} (q : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (U : Op n) (x y : Bits n) :
    (onQubit q g * U) x y =
      g (x q) 0 * U (Function.update x q 0) y + g (x q) 1 * U (Function.update x q 1) y := by
  have hupd : ∀ (b : Fin 2), ∀ j, j ≠ q → x j = Function.update x q b j := by
    intro b j hj
    simp [hj]
  rw [Matrix.mul_apply, sum_onQubit q _ x]
  · simp only [onQubit, Matrix.of_apply, ite_eq_left (hupd 0), ite_eq_left (hupd 1),
      Function.update_self]
  · intro z hz
    simp [onQubit, hz]

private lemma sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma inv_sqrt2_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, sqrt2_sq]
  norm_num

private lemma ccz_update_eq (x : Bits 3) (b : Fin 2) :
    Function.update x 2 b = (fun _ => 1) ↔ (x 0 = 1 ∧ x 1 = 1) ∧ b = 1 := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := congrFun h 0; simpa using this
    · have := congrFun h 1; simpa using this
    · have := congrFun h 2; simpa using this
  · rintro ⟨⟨h0, h1⟩, hb⟩
    funext i
    fin_cases i <;> simp [h0, h1, hb]

private lemma update_eq_iff (x y : Bits 3) (b : Fin 2) :
    Function.update x 2 b = y ↔ (x 0 = y 0 ∧ x 1 = y 1) ∧ y 2 = b := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := congrFun h 0; simpa using this
    · have := congrFun h 1; simpa using this
    · have := congrFun h 2; simpa using this.symm
  · rintro ⟨⟨h0, h1⟩, h2⟩
    funext i
    fin_cases i <;> simp [h0, h1, h2]

private lemma h_ccz_h_entry (x y : Bits 3) :
    ((Gate.H (2 : Fin 3)).mat * ccz * (Gate.H (2 : Fin 3)).mat) x y = toffoli x y := by
  simp only [Gate.mat, Matrix.mul_assoc]
  rw [onQubit_mul_apply]
  have hmul : ∀ z : Bits 3, (ccz * onQubit (2 : Fin 3) matH) z y =
      (if z = (fun _ => 1) then (-1 : ℂ) else 1) * onQubit (2 : Fin 3) matH z y := by
    intro z
    simp [ccz, Matrix.diagonal_mul]
  rw [hmul, hmul]
  have hmatch0 : (∀ j : Fin 3, j ≠ 2 → Function.update x 2 0 j = y j) ↔
      (x 0 = y 0 ∧ x 1 = y 1) := by
    constructor
    · intro h; exact ⟨by simpa using h 0 (by decide), by simpa using h 1 (by decide)⟩
    · rintro ⟨h0, h1⟩ j hj
      fin_cases j
      · simpa using h0
      · simpa using h1
      · exact absurd rfl hj
  have hmatch1 : (∀ j : Fin 3, j ≠ 2 → Function.update x 2 1 j = y j) ↔
      (x 0 = y 0 ∧ x 1 = y 1) := by
    constructor
    · intro h; exact ⟨by simpa using h 0 (by decide), by simpa using h 1 (by decide)⟩
    · rintro ⟨h0, h1⟩ j hj
      fin_cases j
      · simpa using h0
      · simpa using h1
      · exact absurd rfl hj
  simp only [onQubit, Matrix.of_apply, hmatch0, hmatch1, Function.update_self,
    ccz_update_eq, toffoli]
  by_cases hxy : x 0 = y 0 ∧ x 1 = y 1
  · simp only [hxy]
    have hself : y = x ↔ y 2 = x 2 := by
      constructor
      · intro h; rw [h]
      · intro h; funext i; fin_cases i <;> simp [hxy.1, hxy.2, h]
    have hflip : y = Function.update x 2 (1 - x 2) ↔ y 2 = 1 - x 2 := by
      rw [eq_comm, update_eq_iff]
      exact and_iff_right hxy
    by_cases h01 : y 0 = 1 ∧ y 1 = 1
    · simp only [h01, true_and, ite_true, Fin.isValue, Fin.reduceEq, ite_false,
        one_mul, neg_mul, hflip]
      rcases fin2_cases (x 2) with hx | hx <;> rcases fin2_cases (y 2) with hy | hy <;>
        simp [hx, hy, matH] <;>
        ring_nf <;>
        simp only [inv_sqrt2_sq] <;>
        norm_num
    · simp only [h01, false_and, ite_false, one_mul, hself]
      rcases fin2_cases (x 2) with hx | hx <;> rcases fin2_cases (y 2) with hy | hy <;>
        simp [hx, hy, matH] <;>
        ring_nf <;>
        simp only [inv_sqrt2_sq] <;>
        norm_num
  · simp only [hxy, ite_false, mul_zero]
    have hne : y ≠ x := by
      intro h; apply hxy; rw [h]; exact ⟨rfl, rfl⟩
    have hne' : y ≠ Function.update x 2 (1 - x 2) := by
      intro h; apply hxy
      rw [h]; simp
    simp [hne, hne']

end PEqualBQP.Outside.L_deq_16

theorem PEqualBQP.Outside.L_deq_16 :
    (PEqualBQP.Gate.H (2 : Fin 3)).mat * PEqualBQP.ccz * (PEqualBQP.Gate.H (2 : Fin 3)).mat =
      PEqualBQP.toffoli := by
  ext x y
  exact PEqualBQP.Outside.L_deq_16.h_ccz_h_entry x y
