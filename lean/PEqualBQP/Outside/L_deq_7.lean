-- PBQP value 5
import PEqualBQP.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace PEqualBQP.Outside.L_deq_7_aux

open PEqualBQP Complex Matrix

private def targetCircuit : Circuit 2 :=
  [.T 0, .H 1, .CNOT 1 0, .Tdg 0, .H 0, .T 1, .CNOT 0 1, .T 1, .S 0, .H 1, .Tdg 1]

/-! ### Algebraic identities for `√2` and `ω` -/

private lemma sqrt2_real_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast sqrt2_real_sq

private lemma sqrt2_mul_sqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← sq]; exact sqrt2_sq

private lemma inv_sqrt2_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * 2 = 1 := by
  rw [inv_pow, sqrt2_sq]
  norm_num

private lemma inv_sqrt2_mul_inv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← sq, inv_pow, sqrt2_sq]
  norm_num

private lemma sqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h
  have h0 : Real.sqrt 2 = 0 := by exact_mod_cast h
  have := sqrt2_real_sq
  rw [h0] at this
  norm_num at this

private lemma sqrt2_mul_omega : (Real.sqrt 2 : ℂ) * omega = 1 + Complex.I := by
  unfold omega
  rw [mul_div_cancel₀ _ sqrt2_ne_zero]

private lemma star_omega_eq : star omega = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
  unfold omega
  simp [Complex.conj_ofReal, sub_eq_add_neg]

private lemma sqrt2_mul_star_omega : (Real.sqrt 2 : ℂ) * star omega = 1 - Complex.I := by
  rw [star_omega_eq, mul_div_cancel₀ _ sqrt2_ne_zero]

private lemma omega_sq : omega ^ 2 = Complex.I := by
  have h1 := congrArg (fun z : ℂ => z ^ 2) sqrt2_mul_omega
  simp only [mul_pow, sqrt2_sq] at h1
  have h2 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by ring_nf; simp [Complex.I_sq]
  rw [h2] at h1
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h1

private lemma star_omega_sq : (star omega) ^ 2 = -Complex.I := by
  have h1 := congrArg (fun z : ℂ => z ^ 2) sqrt2_mul_star_omega
  simp only [mul_pow, sqrt2_sq] at h1
  have h2 : (1 - Complex.I) ^ 2 = 2 * (-Complex.I) := by ring_nf; simp [Complex.I_sq]; ring
  rw [h2] at h1
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h1

private lemma omega_mul_star_omega : omega * star omega = 1 := by
  have h1 : ((Real.sqrt 2 : ℂ) * omega) * ((Real.sqrt 2 : ℂ) * star omega) =
      (1 + Complex.I) * (1 - Complex.I) := by
    rw [sqrt2_mul_omega, sqrt2_mul_star_omega]
  have h2 : (1 + Complex.I) * (1 - Complex.I) = 2 := by ring_nf; simp [Complex.I_sq]; norm_num
  rw [h2] at h1
  have h3 : ((Real.sqrt 2 : ℂ) * omega) * ((Real.sqrt 2 : ℂ) * star omega) =
      2 * (omega * star omega) := by
    calc ((Real.sqrt 2 : ℂ) * omega) * ((Real.sqrt 2 : ℂ) * star omega)
        = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * (omega * star omega) := by ring
      _ = 2 * (omega * star omega) := by rw [sqrt2_mul_sqrt2]
  rw [h3] at h1
  have h4 : (2 : ℂ) * (omega * star omega) = 2 * 1 := by simpa using h1
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h4

/-! ### Helpers for `Bits 2` -/

private lemma bits2_ext {x y : Bits 2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

private lemma sum_bits2 {M : Type*} [AddCommMonoid M] (f : Bits 2 → M) :
    ∑ x : Bits 2, f x = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : Fin 2 × Fin 2 ≃ Bits 2 :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun x => (x 0, x 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun x => bits2_ext rfl rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, e, add_assoc]

private lemma prod_bits2 {M : Type*} [CommMonoid M] (f : Bits 2 → M) :
    ∏ x : Bits 2, f x = f ![0, 0] * f ![0, 1] * f ![1, 0] * f ![1, 1] := by
  let e : Fin 2 × Fin 2 ≃ Bits 2 :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun x => (x 0, x 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun x => bits2_ext rfl rfl }
  rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
  simp [Fin.prod_univ_two, e, mul_assoc]

/-! ### Part 1: Determinant Parity (`(det C.mat)^2 = (-1)^C.tCount`) -/

private def kron2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Op 2 :=
  Matrix.of fun x y => A (x 0) (y 0) * B (x 1) (y 1)

private lemma kron2_mul (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 A B * kron2 C D = kron2 (A * C) (B * D) := by
  ext x y
  simp only [Matrix.mul_apply, kron2, Matrix.of_apply, sum_bits2, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma kron2_one : kron2 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
  ext x y
  simp only [kron2, Matrix.of_apply, Matrix.one_apply]
  by_cases h0 : x 0 = y 0 <;> by_cases h1 : x 1 = y 1
  · have hxy : x = y := bits2_ext h0 h1
    simp [h0, h1, hxy]
  · have hxy : x ≠ y := fun h => h1 (congrFun h 1)
    simp [h1, hxy]
  · have hxy : x ≠ y := fun h => h0 (congrFun h 0)
    simp [h0, hxy]
  · have hxy : x ≠ y := fun h => h0 (congrFun h 0)
    simp [h0, hxy]

private lemma kron2_conjTranspose (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron2 A B)ᴴ = kron2 Aᴴ Bᴴ := by
  ext x y
  simp [kron2, Matrix.conjTranspose_apply]

private lemma onQubit_zero (g : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit (0 : Fin 2) g = kron2 g 1 := by
  ext x y
  simp only [onQubit, kron2, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : x 1 = y 1
  · have hall : ∀ j : Fin 2, j ≠ 0 → x j = y j := by
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · exact h1
    simp [hall, h1]
  · have hnot : ¬ ∀ j : Fin 2, j ≠ 0 → x j = y j := fun h => h1 (h 1 (by decide))
    simp [hnot, h1]

private lemma onQubit_one (g : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit (1 : Fin 2) g = kron2 1 g := by
  ext x y
  simp only [onQubit, kron2, Matrix.of_apply, Matrix.one_apply]
  by_cases h0 : x 0 = y 0
  · have hall : ∀ j : Fin 2, j ≠ 1 → x j = y j := by
      intro j hj
      fin_cases j
      · exact h0
      · exact absurd rfl hj
    simp [hall, h0]
  · have hnot : ¬ ∀ j : Fin 2, j ≠ 1 → x j = y j := fun h => h0 (h 0 (by decide))
    simp [hnot, h0]

private lemma matH_sq : matH * matH = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matH, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv] <;>
    ring_nf <;> simp [sqrt2_sq] <;> norm_num

private lemma matX_sq : matX * matX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matX, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matZ_sq : matZ * matZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma controlled_self (c : Fin 2) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    controlled c c g = 1 := by
  ext x y; simp [controlled, Matrix.one_apply]

private lemma onQubit_diagonal (q : Fin 2) (d : Fin 2 → ℂ) :
    onQubit q (Matrix.diagonal d) = Matrix.diagonal (fun x : Bits 2 => d (x q)) := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : ¬ ((∀ j, j ≠ q → x j = y j) ∧ x q = y q) := by
      rintro ⟨h1, h2⟩
      apply hxy
      funext j
      by_cases hj : j = q
      · subst hj; exact h2
      · exact h1 j hj
    by_cases h1 : ∀ j, j ≠ q → x j = y j
    · have h2 : x q ≠ y q := fun h => hne ⟨h1, h⟩
      simp [hxy, h1, h2]
    · simp [hxy, h1]

private lemma matS_eq_diag : matS = Matrix.diagonal ![1, Complex.I] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS]

private lemma matSdg_eq_diag : matSdg = Matrix.diagonal ![1, -Complex.I] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matSdg]

private lemma matT_eq_diag : matT = Matrix.diagonal ![1, omega] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matT]

private lemma matTdg_eq_diag : matTdg = Matrix.diagonal ![1, star omega] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matTdg]

private def cnot01Perm (x : Bits 2) : Bits 2 := ![x 0, x 1 + x 0]
private def cnot10Perm (x : Bits 2) : Bits 2 := ![x 0 + x 1, x 1]

private lemma fin2_add_self_cancel (a b : Fin 2) : a + b + b = a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma cnot01Perm_invol (x : Bits 2) : cnot01Perm (cnot01Perm x) = x := by
  apply bits2_ext
  · simp [cnot01Perm]
  · simp only [cnot01Perm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact fin2_add_self_cancel (x 1) (x 0)

private lemma cnot10Perm_invol (x : Bits 2) : cnot10Perm (cnot10Perm x) = x := by
  apply bits2_ext
  · simp only [cnot10Perm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact fin2_add_self_cancel (x 0) (x 1)
  · simp [cnot10Perm]

private lemma controlled_01_matX :
    controlled (0 : Fin 2) 1 matX = Matrix.of fun x y : Bits 2 => if y = cnot01Perm x then 1 else 0 := by
  ext x y
  have hxe : x = ![x 0, x 1] := bits2_ext rfl rfl
  have hye : y = ![y 0, y 1] := bits2_ext rfl rfl
  rw [hxe, hye]
  generalize x 0 = a0; generalize x 1 = a1; generalize y 0 = b0; generalize y 1 = b1
  fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp [controlled, cnot01Perm, matX, Fin.forall_fin_two]

private lemma controlled_10_matX :
    controlled (1 : Fin 2) 0 matX = Matrix.of fun x y : Bits 2 => if y = cnot10Perm x then 1 else 0 := by
  ext x y
  have hxe : x = ![x 0, x 1] := bits2_ext rfl rfl
  have hye : y = ![y 0, y 1] := bits2_ext rfl rfl
  rw [hxe, hye]
  generalize x 0 = a0; generalize x 1 = a1; generalize y 0 = b0; generalize y 1 = b1
  fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp [controlled, cnot10Perm, matX, Fin.forall_fin_two]

private def czSign (x : Bits 2) : ℂ := if x 0 = 1 ∧ x 1 = 1 then -1 else 1

private lemma controlled_01_matZ :
    controlled (0 : Fin 2) 1 matZ = Matrix.diagonal czSign := by
  ext x y
  have hxe : x = ![x 0, x 1] := bits2_ext rfl rfl
  have hye : y = ![y 0, y 1] := bits2_ext rfl rfl
  rw [hxe, hye]
  generalize x 0 = a0; generalize x 1 = a1; generalize y 0 = b0; generalize y 1 = b1
  fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp [controlled, czSign, matZ, Matrix.diagonal_apply, Fin.forall_fin_two]

private lemma controlled_10_matZ :
    controlled (1 : Fin 2) 0 matZ = Matrix.diagonal czSign := by
  ext x y
  have hxe : x = ![x 0, x 1] := bits2_ext rfl rfl
  have hye : y = ![y 0, y 1] := bits2_ext rfl rfl
  rw [hxe, hye]
  generalize x 0 = a0; generalize x 1 = a1; generalize y 0 = b0; generalize y 1 = b1
  fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp [controlled, czSign, matZ, Matrix.diagonal_apply, Fin.forall_fin_two]

private lemma perm_mat_sq (σ : Bits 2 → Bits 2) (hσ : ∀ x, σ (σ x) = x) :
    (Matrix.of fun x y : Bits 2 => if y = σ x then (1 : ℂ) else 0) *
    (Matrix.of fun x y : Bits 2 => if y = σ x then (1 : ℂ) else 0) = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ x)]
  · simp [hσ x, eq_comm]
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma det_sq_of_sq_one {M : Op 2} (h : M * M = 1) : M.det ^ 2 = 1 := by
  rw [sq, ← Matrix.det_mul, h, Matrix.det_one]

private lemma gate_det_sq (g : Gate 2) :
    g.mat.det ^ 2 = if g.isT then -1 else 1 := by
  cases g with
  | H q =>
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ↓reduceIte]
    apply det_sq_of_sq_one
    fin_cases q
    · dsimp; rw [onQubit_zero, kron2_mul, matH_sq, one_mul, kron2_one]
    · dsimp; rw [onQubit_one, kron2_mul, one_mul, matH_sq, kron2_one]
  | X q =>
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ↓reduceIte]
    apply det_sq_of_sq_one
    fin_cases q
    · dsimp; rw [onQubit_zero, kron2_mul, matX_sq, one_mul, kron2_one]
    · dsimp; rw [onQubit_one, kron2_mul, one_mul, matX_sq, kron2_one]
  | Z q =>
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ↓reduceIte]
    apply det_sq_of_sq_one
    fin_cases q
    · dsimp; rw [onQubit_zero, kron2_mul, matZ_sq, one_mul, kron2_one]
    · dsimp; rw [onQubit_one, kron2_mul, one_mul, matZ_sq, kron2_one]
  | S q =>
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ↓reduceIte, matS_eq_diag, onQubit_diagonal,
      Matrix.det_diagonal, prod_bits2]
    fin_cases q <;> simp [Complex.I_sq]
  | Sdg q =>
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ↓reduceIte, matSdg_eq_diag, onQubit_diagonal,
      Matrix.det_diagonal, prod_bits2]
    fin_cases q <;> simp [Complex.I_sq]
  | T q =>
    simp only [Gate.mat, Gate.isT, ↓reduceIte, matT_eq_diag, onQubit_diagonal,
      Matrix.det_diagonal, prod_bits2]
    fin_cases q <;> simp [← sq, omega_sq, Complex.I_sq]
  | Tdg q =>
    simp only [Gate.mat, Gate.isT, ↓reduceIte, matTdg_eq_diag, onQubit_diagonal,
      Matrix.det_diagonal, prod_bits2]
    have h : ((starRingEnd ℂ) omega) ^ 2 = -Complex.I := star_omega_sq
    fin_cases q <;> simp [mul_assoc, ← sq, h, Complex.I_sq]
  | CNOT c t =>
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ↓reduceIte]
    apply det_sq_of_sq_one
    fin_cases c <;> fin_cases t <;> dsimp
    · rw [controlled_self, one_mul]
    · rw [controlled_01_matX]; exact perm_mat_sq cnot01Perm cnot01Perm_invol
    · rw [controlled_10_matX]; exact perm_mat_sq cnot10Perm cnot10Perm_invol
    · rw [controlled_self, one_mul]
  | CZ c t =>
    simp only [Gate.mat, Gate.isT, Bool.false_eq_true, ↓reduceIte]
    apply det_sq_of_sq_one
    fin_cases c <;> fin_cases t <;> dsimp
    · rw [controlled_self, one_mul]
    · rw [controlled_01_matZ, Matrix.diagonal_mul_diagonal]
      ext x y; simp only [Matrix.diagonal_apply, Matrix.one_apply, czSign]
      split_ifs <;> norm_num
    · rw [controlled_10_matZ, Matrix.diagonal_mul_diagonal]
      ext x y; simp only [Matrix.diagonal_apply, Matrix.one_apply, czSign]
      split_ifs <;> norm_num
    · rw [controlled_self, one_mul]

private lemma circuit_mat_append (C : Circuit 2) (g : Gate 2) :
    Circuit.mat (C ++ [g]) = g.mat * Circuit.mat C := by
  simp [Circuit.mat, List.foldl_append]

private lemma circuit_tCount_append (C : Circuit 2) (g : Gate 2) :
    Circuit.tCount (C ++ [g]) = Circuit.tCount C + if g.isT then 1 else 0 := by
  unfold Circuit.tCount
  rw [List.countP_append]
  cases h : g.isT <;> simp [h]

private lemma circuit_det_sq (C : Circuit 2) :
    C.mat.det ^ 2 = (-1 : ℂ) ^ C.tCount := by
  induction C using List.reverseRecOn with
  | nil => simp [Circuit.mat, Circuit.tCount]
  | append_singleton C g ih =>
    rw [circuit_mat_append, circuit_tCount_append, Matrix.det_mul, mul_pow, ih, gate_det_sq]
    cases g.isT <;> simp [pow_succ, mul_comm]

/-! ### Part 2: Channel Representation over `ℤ[√2]` -/

private def matY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

private def pauli1 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => matX
  | 2 => matY
  | 3 => matZ

private def pauli2 (p0 p1 : Fin 4) : Op 2 := kron2 (pauli1 p0) (pauli1 p1)

private noncomputable def z2Eval (c : ℤ × ℤ) : ℂ := (c.1 : ℂ) + (c.2 : ℂ) * (Real.sqrt 2 : ℂ)

private lemma z2Eval_add (a b : ℤ × ℤ) :
    z2Eval (a.1 + b.1, a.2 + b.2) = z2Eval a + z2Eval b := by
  simp only [z2Eval, Int.cast_add]; ring

private lemma z2Eval_sub (a b : ℤ × ℤ) :
    z2Eval (a.1 - b.1, a.2 - b.2) = z2Eval a - z2Eval b := by
  simp only [z2Eval, Int.cast_sub]; ring

private lemma z2Eval_neg (a : ℤ × ℤ) :
    z2Eval (-a.1, -a.2) = -z2Eval a := by
  simp only [z2Eval, Int.cast_neg]; ring

private lemma z2Eval_mulSqrt2 (a : ℤ × ℤ) :
    z2Eval (2 * a.2, a.1) = (Real.sqrt 2 : ℂ) * z2Eval a := by
  simp only [z2Eval, Int.cast_mul, Int.cast_ofNat]
  calc (2 : ℂ) * (a.2 : ℂ) + (a.1 : ℂ) * (Real.sqrt 2 : ℂ)
      = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * (a.2 : ℂ) + (a.1 : ℂ) * (Real.sqrt 2 : ℂ) := by
          rw [sqrt2_mul_sqrt2]
    _ = (Real.sqrt 2 : ℂ) * ((a.1 : ℂ) + (a.2 : ℂ) * (Real.sqrt 2 : ℂ)) := by ring

private lemma z2Eval_pow_sqrt2 (k : ℕ) (a : ℤ × ℤ) :
    ∃ b : ℤ × ℤ, (Real.sqrt 2 : ℂ) ^ k * z2Eval a = z2Eval b := by
  induction k with
  | zero => exact ⟨a, by simp⟩
  | succ k ih =>
    rcases ih with ⟨b, hb⟩
    refine ⟨(2 * b.2, b.1), ?_⟩
    rw [pow_succ', mul_assoc, hb, z2Eval_mulSqrt2]

/-! #### 1-qubit Pauli conjugation lemmas -/

private lemma conj_H (p : Fin 4) :
    matH * pauli1 p * matHᴴ =
      match p with
      | 0 => pauli1 0
      | 1 => pauli1 3
      | 2 => -pauli1 2
      | 3 => pauli1 1 := by
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [matH, pauli1, matX, matY, matZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.conj_ofReal, div_eq_mul_inv] <;>
    ring_nf <;> simp [sqrt2_sq] <;> ring

private lemma conj_S (p : Fin 4) :
    matS * pauli1 p * matSᴴ =
      match p with
      | 0 => pauli1 0
      | 1 => pauli1 2
      | 2 => -pauli1 1
      | 3 => pauli1 3 := by
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [matS, pauli1, matX, matY, matZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.I_sq]

private lemma conj_Sdg (p : Fin 4) :
    matSdg * pauli1 p * matSdgᴴ =
      match p with
      | 0 => pauli1 0
      | 1 => -pauli1 2
      | 2 => pauli1 1
      | 3 => pauli1 3 := by
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [matSdg, pauli1, matX, matY, matZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.I_sq]

private lemma conj_X (p : Fin 4) :
    matX * pauli1 p * matXᴴ =
      match p with
      | 0 => pauli1 0
      | 1 => pauli1 1
      | 2 => -pauli1 2
      | 3 => -pauli1 3 := by
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, matX, matY, matZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma conj_Z (p : Fin 4) :
    matZ * pauli1 p * matZᴴ =
      match p with
      | 0 => pauli1 0
      | 1 => -pauli1 1
      | 2 => -pauli1 2
      | 3 => pauli1 3 := by
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, matX, matY, matZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma matT_ct : matTᴴ = matTdg := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matT, matTdg, Matrix.conjTranspose_apply]

private lemma matTdg_ct : matTdgᴴ = matT := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matT, matTdg, Matrix.conjTranspose_apply]

private lemma conj_T (p : Fin 4) :
    (Real.sqrt 2 : ℂ) • (matT * pauli1 p * matTᴴ) =
      match p with
      | 0 => (Real.sqrt 2 : ℂ) • pauli1 0
      | 1 => pauli1 1 + pauli1 2
      | 2 => -pauli1 1 + pauli1 2
      | 3 => (Real.sqrt 2 : ℂ) • pauli1 3 := by
  rw [matT_ct]
  have h1 : (Real.sqrt 2 : ℂ) * (starRingEnd ℂ) omega = 1 - Complex.I := sqrt2_mul_star_omega
  have h2 : (Real.sqrt 2 : ℂ) * omega = 1 + Complex.I := sqrt2_mul_omega
  have h3 : omega * (starRingEnd ℂ) omega = 1 := omega_mul_star_omega
  have h4 : (Real.sqrt 2 : ℂ) * (omega * Complex.I) = -1 + Complex.I := by
    calc (Real.sqrt 2 : ℂ) * (omega * Complex.I)
        = ((Real.sqrt 2 : ℂ) * omega) * Complex.I := by ring
      _ = (1 + Complex.I) * Complex.I := by rw [h2]
      _ = -1 + Complex.I := by ring_nf; simp [Complex.I_sq]; ring
  have h5 : (Real.sqrt 2 : ℂ) * (Complex.I * (starRingEnd ℂ) omega) = 1 + Complex.I := by
    calc (Real.sqrt 2 : ℂ) * (Complex.I * (starRingEnd ℂ) omega)
        = Complex.I * ((Real.sqrt 2 : ℂ) * (starRingEnd ℂ) omega) := by ring
      _ = Complex.I * (1 - Complex.I) := by rw [h1]
      _ = 1 + Complex.I := by ring_nf; simp [Complex.I_sq]; ring
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, matT, matTdg, matX, matY, matZ, Matrix.mul_apply, Fin.sum_univ_two, star_def,
      h1, h2, h3, h4, h5] <;> ring

private lemma conj_Tdg (p : Fin 4) :
    (Real.sqrt 2 : ℂ) • (matTdg * pauli1 p * matTdgᴴ) =
      match p with
      | 0 => (Real.sqrt 2 : ℂ) • pauli1 0
      | 1 => pauli1 1 - pauli1 2
      | 2 => pauli1 1 + pauli1 2
      | 3 => (Real.sqrt 2 : ℂ) • pauli1 3 := by
  rw [matTdg_ct]
  have h1 : (Real.sqrt 2 : ℂ) * (starRingEnd ℂ) omega = 1 - Complex.I := sqrt2_mul_star_omega
  have h2 : (Real.sqrt 2 : ℂ) * omega = 1 + Complex.I := sqrt2_mul_omega
  have h3 : (starRingEnd ℂ) omega * omega = 1 := by rw [mul_comm]; exact omega_mul_star_omega
  have h4 : (Real.sqrt 2 : ℂ) * ((starRingEnd ℂ) omega * Complex.I) = 1 + Complex.I := by
    calc (Real.sqrt 2 : ℂ) * ((starRingEnd ℂ) omega * Complex.I)
        = ((Real.sqrt 2 : ℂ) * (starRingEnd ℂ) omega) * Complex.I := by ring
      _ = (1 - Complex.I) * Complex.I := by rw [h1]
      _ = 1 + Complex.I := by ring_nf; simp [Complex.I_sq]; ring
  have h5 : (Real.sqrt 2 : ℂ) * (Complex.I * omega) = -1 + Complex.I := by
    calc (Real.sqrt 2 : ℂ) * (Complex.I * omega)
        = Complex.I * ((Real.sqrt 2 : ℂ) * omega) := by ring
      _ = Complex.I * (1 + Complex.I) := by rw [h2]
      _ = -1 + Complex.I := by ring_nf; simp [Complex.I_sq]; ring
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, matT, matTdg, matX, matY, matZ, Matrix.mul_apply, Fin.sum_univ_two, star_def,
      h1, h2, h3, h4, h5] <;> ring

/-! #### 2-qubit Pauli conjugation lemmas (`CNOT`, `CZ`) -/

private def cnot01Map : Fin 4 → Fin 4 → Bool × Fin 4 × Fin 4
  | 0, 0 => (false, 0, 0)
  | 0, 1 => (false, 0, 1)
  | 0, 2 => (false, 3, 2)
  | 0, 3 => (false, 3, 3)
  | 1, 0 => (false, 1, 1)
  | 1, 1 => (false, 1, 0)
  | 1, 2 => (false, 2, 3)
  | 1, 3 => (true,  2, 2)
  | 2, 0 => (false, 2, 1)
  | 2, 1 => (false, 2, 0)
  | 2, 2 => (true,  1, 3)
  | 2, 3 => (false, 1, 2)
  | 3, 0 => (false, 3, 0)
  | 3, 1 => (false, 3, 1)
  | 3, 2 => (false, 0, 2)
  | 3, 3 => (false, 0, 3)

private def cz01Map : Fin 4 → Fin 4 → Bool × Fin 4 × Fin 4
  | 0, 0 => (false, 0, 0)
  | 0, 1 => (false, 3, 1)
  | 0, 2 => (false, 3, 2)
  | 0, 3 => (false, 0, 3)
  | 1, 0 => (false, 1, 3)
  | 1, 1 => (false, 2, 2)
  | 1, 2 => (true,  2, 1)
  | 1, 3 => (false, 1, 0)
  | 2, 0 => (false, 2, 3)
  | 2, 1 => (true,  1, 2)
  | 2, 2 => (false, 1, 1)
  | 2, 3 => (false, 2, 0)
  | 3, 0 => (false, 3, 0)
  | 3, 1 => (false, 0, 1)
  | 3, 2 => (false, 0, 2)
  | 3, 3 => (false, 3, 3)

private lemma perm_conj_apply (σ : Bits 2 → Bits 2) (M : Op 2) (x y : Bits 2) :
    ((Matrix.of fun a b : Bits 2 => if b = σ a then (1 : ℂ) else 0) * M *
     (Matrix.of fun a b : Bits 2 => if b = σ a then (1 : ℂ) else 0)ᴴ) x y = M (σ x) (σ y) := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (σ y)]
  · rw [Finset.sum_eq_single (σ x)]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hw
    have hneq : ¬ (w = σ y) := hw
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma diag_conj_apply (d : Bits 2 → ℂ) (hd : ∀ x, star (d x) = d x) (M : Op 2) (x y : Bits 2) :
    (Matrix.diagonal d * M * (Matrix.diagonal d)ᴴ) x y = d x * M x y * d y := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply, hd]

private lemma conj_cnot01 (p0 p1 : Fin 4) :
    controlled (0 : Fin 2) 1 matX * pauli2 p0 p1 * (controlled (0 : Fin 2) 1 matX)ᴴ =
      let r := cnot01Map p0 p1
      (if r.1 then (-1 : ℂ) else 1) • pauli2 r.2.1 r.2.2 := by
  rw [controlled_01_matX]
  ext x y
  rw [perm_conj_apply cnot01Perm]
  have hxe : x = ![x 0, x 1] := bits2_ext rfl rfl
  have hye : y = ![y 0, y 1] := bits2_ext rfl rfl
  rw [hxe, hye]
  generalize x 0 = a0; generalize x 1 = a1; generalize y 0 = b0; generalize y 1 = b1
  fin_cases p0 <;> fin_cases p1 <;>
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp [cnot01Map, cnot01Perm, pauli2, kron2, pauli1, matX, matY, matZ, Matrix.one_apply, Complex.I_sq]

private lemma conj_cnot10 (p0 p1 : Fin 4) :
    controlled (1 : Fin 2) 0 matX * pauli2 p0 p1 * (controlled (1 : Fin 2) 0 matX)ᴴ =
      let r := cnot01Map p1 p0
      (if r.1 then (-1 : ℂ) else 1) • pauli2 r.2.2 r.2.1 := by
  rw [controlled_10_matX]
  ext x y
  rw [perm_conj_apply cnot10Perm]
  have hxe : x = ![x 0, x 1] := bits2_ext rfl rfl
  have hye : y = ![y 0, y 1] := bits2_ext rfl rfl
  rw [hxe, hye]
  generalize x 0 = a0; generalize x 1 = a1; generalize y 0 = b0; generalize y 1 = b1
  fin_cases p0 <;> fin_cases p1 <;>
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp [cnot01Map, cnot10Perm, pauli2, kron2, pauli1, matX, matY, matZ, Matrix.one_apply, Complex.I_sq]

private lemma conj_cz01 (p0 p1 : Fin 4) :
    controlled (0 : Fin 2) 1 matZ * pauli2 p0 p1 * (controlled (0 : Fin 2) 1 matZ)ᴴ =
      let r := cz01Map p0 p1
      (if r.1 then (-1 : ℂ) else 1) • pauli2 r.2.1 r.2.2 := by
  rw [controlled_01_matZ]
  ext x y
  rw [diag_conj_apply czSign (fun z => by unfold czSign; split_ifs <;> simp)]
  have hxe : x = ![x 0, x 1] := bits2_ext rfl rfl
  have hye : y = ![y 0, y 1] := bits2_ext rfl rfl
  rw [hxe, hye]
  generalize x 0 = a0; generalize x 1 = a1; generalize y 0 = b0; generalize y 1 = b1
  fin_cases p0 <;> fin_cases p1 <;>
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp [cz01Map, czSign, pauli2, kron2, pauli1, matX, matY, matZ, Matrix.one_apply, Complex.I_sq]

private lemma conj_cz10 (p0 p1 : Fin 4) :
    controlled (1 : Fin 2) 0 matZ * pauli2 p0 p1 * (controlled (1 : Fin 2) 0 matZ)ᴴ =
      let r := cz01Map p0 p1
      (if r.1 then (-1 : ℂ) else 1) • pauli2 r.2.1 r.2.2 := by
  rw [controlled_10_matZ, ← controlled_01_matZ]
  exact conj_cz01 p0 p1

/-! #### Computable `ℤ[√2]` Pauli-vector simulator -/

private abbrev PVec := Fin 4 → Fin 4 → ℤ × ℤ

private noncomputable def evalVec (v : PVec) : Op 2 :=
  ∑ p0 : Fin 4, ∑ p1 : Fin 4, z2Eval (v p0 p1) • pauli2 p0 p1

private def z2Neg (a : ℤ × ℤ) : ℤ × ℤ := (-a.1, -a.2)
private def z2Add (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)
private def z2Sub (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.1, a.2 - b.2)
private def z2MulS2 (a : ℤ × ℤ) : ℤ × ℤ := (2 * a.2, a.1)

private def step1H (f : Fin 4 → ℤ × ℤ) : Fin 4 → ℤ × ℤ
  | 0 => f 0
  | 1 => f 3
  | 2 => z2Neg (f 2)
  | 3 => f 1

private def step1S (f : Fin 4 → ℤ × ℤ) : Fin 4 → ℤ × ℤ
  | 0 => f 0
  | 1 => z2Neg (f 2)
  | 2 => f 1
  | 3 => f 3

private def step1Sdg (f : Fin 4 → ℤ × ℤ) : Fin 4 → ℤ × ℤ
  | 0 => f 0
  | 1 => f 2
  | 2 => z2Neg (f 1)
  | 3 => f 3

private def step1X (f : Fin 4 → ℤ × ℤ) : Fin 4 → ℤ × ℤ
  | 0 => f 0
  | 1 => f 1
  | 2 => z2Neg (f 2)
  | 3 => z2Neg (f 3)

private def step1Z (f : Fin 4 → ℤ × ℤ) : Fin 4 → ℤ × ℤ
  | 0 => f 0
  | 1 => z2Neg (f 1)
  | 2 => z2Neg (f 2)
  | 3 => f 3

private def step1T (f : Fin 4 → ℤ × ℤ) : Fin 4 → ℤ × ℤ
  | 0 => z2MulS2 (f 0)
  | 1 => z2Sub (f 1) (f 2)
  | 2 => z2Add (f 1) (f 2)
  | 3 => z2MulS2 (f 3)

private def step1Tdg (f : Fin 4 → ℤ × ℤ) : Fin 4 → ℤ × ℤ
  | 0 => z2MulS2 (f 0)
  | 1 => z2Add (f 1) (f 2)
  | 2 => z2Sub (f 2) (f 1)
  | 3 => z2MulS2 (f 3)

private def onAxis (q : Fin 2) (step : (Fin 4 → ℤ × ℤ) → (Fin 4 → ℤ × ℤ)) (v : PVec) : PVec :=
  match q with
  | 0 => fun p0 p1 => step (fun r => v r p1) p0
  | 1 => fun p0 p1 => step (fun r => v p0 r) p1

private def stepGate (g : Gate 2) (v : PVec) : PVec :=
  match g with
  | .H q => onAxis q step1H v
  | .S q => onAxis q step1S v
  | .Sdg q => onAxis q step1Sdg v
  | .X q => onAxis q step1X v
  | .Z q => onAxis q step1Z v
  | .T q => onAxis q step1T v
  | .Tdg q => onAxis q step1Tdg v
  | .CNOT c t =>
    if c = t then v
    else if c = 0 then
      fun p0 p1 =>
        let r := cnot01Map p0 p1
        if r.1 then z2Neg (v r.2.1 r.2.2) else v r.2.1 r.2.2
    else
      fun p0 p1 =>
        let r := cnot01Map p1 p0
        if r.1 then z2Neg (v r.2.2 r.2.1) else v r.2.2 r.2.1
  | .CZ c t =>
    if c = t then v
    else
      fun p0 p1 =>
        let r := cz01Map p0 p1
        if r.1 then z2Neg (v r.2.1 r.2.2) else v r.2.1 r.2.2

private lemma sum_fin4 {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    ∑ p : Fin 4, f p = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_four, add_assoc]

private lemma kron2_add_left (A₁ A₂ B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 (A₁ + A₂) B = kron2 A₁ B + kron2 A₂ B := by
  ext x y; simp [kron2, add_mul]

private lemma kron2_add_right (A B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 A (B₁ + B₂) = kron2 A B₁ + kron2 A B₂ := by
  ext x y; simp [kron2, mul_add]

private lemma kron2_smul_left (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 (c • A) B = c • kron2 A B := by
  ext x y; simp [kron2, mul_assoc]

private lemma kron2_smul_right (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 A (c • B) = c • kron2 A B := by
  ext x y; simp [kron2, mul_left_comm]

private lemma conj_onQubit_0 (g : Matrix (Fin 2) (Fin 2) ℂ) (p0 p1 : Fin 4) :
    onQubit (0 : Fin 2) g * pauli2 p0 p1 * (onQubit (0 : Fin 2) g)ᴴ =
      kron2 (g * pauli1 p0 * gᴴ) (pauli1 p1) := by
  simp only [pauli2, onQubit_zero, kron2_conjTranspose, Matrix.conjTranspose_one, kron2_mul,
    one_mul, mul_one]

private lemma conj_onQubit_1 (g : Matrix (Fin 2) (Fin 2) ℂ) (p0 p1 : Fin 4) :
    onQubit (1 : Fin 2) g * pauli2 p0 p1 * (onQubit (1 : Fin 2) g)ᴴ =
      kron2 (pauli1 p0) (g * pauli1 p1 * gᴴ) := by
  simp only [pauli2, onQubit_one, kron2_conjTranspose, Matrix.conjTranspose_one, kron2_mul,
    one_mul, mul_one]

private lemma conj_evalVec (U : Op 2) (v : PVec) :
    U * evalVec v * Uᴴ =
      ∑ p0 : Fin 4, ∑ p1 : Fin 4, z2Eval (v p0 p1) • (U * pauli2 p0 p1 * Uᴴ) := by
  simp only [evalVec, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

private lemma evalVec_step1_axis0 (g : Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ)
    (step : (Fin 4 → ℤ × ℤ) → (Fin 4 → ℤ × ℤ))
    (hstep : ∀ f : Fin 4 → ℤ × ℤ,
      ∑ p : Fin 4, z2Eval (step f p) • pauli1 p =
        s • ∑ p : Fin 4, z2Eval (f p) • (g * pauli1 p * gᴴ))
    (v : PVec) :
    evalVec (onAxis 0 step v) = s • (onQubit 0 g * evalVec v * (onQubit 0 g)ᴴ) := by
  rw [conj_evalVec]
  unfold evalVec onAxis
  simp only [Finset.smul_sum, conj_onQubit_0, smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  have hf := hstep (fun r => v r p1)
  have hL : ∑ p0 : Fin 4, z2Eval (step (fun r => v r p1) p0) • pauli2 p0 p1 =
      kron2 (∑ p0 : Fin 4, z2Eval (step (fun r => v r p1) p0) • pauli1 p0) (pauli1 p1) := by
    simp only [pauli2, sum_fin4, kron2_add_left, kron2_smul_left]
  have hR : ∑ p0 : Fin 4, (s * z2Eval (v p0 p1)) • kron2 (g * pauli1 p0 * gᴴ) (pauli1 p1) =
      kron2 (s • ∑ p0 : Fin 4, z2Eval (v p0 p1) • (g * pauli1 p0 * gᴴ)) (pauli1 p1) := by
    simp only [sum_fin4, smul_add, smul_smul, kron2_add_left, kron2_smul_left]
  rw [hL, hR, hf]

private lemma evalVec_step1_axis1 (g : Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ)
    (step : (Fin 4 → ℤ × ℤ) → (Fin 4 → ℤ × ℤ))
    (hstep : ∀ f : Fin 4 → ℤ × ℤ,
      ∑ p : Fin 4, z2Eval (step f p) • pauli1 p =
        s • ∑ p : Fin 4, z2Eval (f p) • (g * pauli1 p * gᴴ))
    (v : PVec) :
    evalVec (onAxis 1 step v) = s • (onQubit 1 g * evalVec v * (onQubit 1 g)ᴴ) := by
  rw [conj_evalVec]
  unfold evalVec onAxis
  simp only [Finset.smul_sum, conj_onQubit_1, smul_smul]
  refine Finset.sum_congr rfl fun p0 _ => ?_
  have hf := hstep (fun r => v p0 r)
  have hL : ∑ p1 : Fin 4, z2Eval (step (fun r => v p0 r) p1) • pauli2 p0 p1 =
      kron2 (pauli1 p0) (∑ p1 : Fin 4, z2Eval (step (fun r => v p0 r) p1) • pauli1 p1) := by
    simp only [pauli2, sum_fin4, kron2_add_right, kron2_smul_right]
  have hR : ∑ p1 : Fin 4, (s * z2Eval (v p0 p1)) • kron2 (pauli1 p0) (g * pauli1 p1 * gᴴ) =
      kron2 (pauli1 p0) (s • ∑ p1 : Fin 4, z2Eval (v p0 p1) • (g * pauli1 p1 * gᴴ)) := by
    simp only [sum_fin4, smul_add, smul_smul, kron2_add_right, kron2_smul_right]
  rw [hL, hR, hf]

private lemma step1H_ok (f : Fin 4 → ℤ × ℤ) :
    ∑ p : Fin 4, z2Eval (step1H f p) • pauli1 p =
      (1 : ℂ) • ∑ p : Fin 4, z2Eval (f p) • (matH * pauli1 p * matHᴴ) := by
  simp only [sum_fin4, step1H, conj_H, one_smul, z2Neg, z2Eval_neg, smul_neg, neg_smul]
  abel

private lemma step1S_ok (f : Fin 4 → ℤ × ℤ) :
    ∑ p : Fin 4, z2Eval (step1S f p) • pauli1 p =
      (1 : ℂ) • ∑ p : Fin 4, z2Eval (f p) • (matS * pauli1 p * matSᴴ) := by
  simp only [sum_fin4, step1S, conj_S, one_smul, z2Neg, z2Eval_neg, smul_neg, neg_smul]
  abel

private lemma step1Sdg_ok (f : Fin 4 → ℤ × ℤ) :
    ∑ p : Fin 4, z2Eval (step1Sdg f p) • pauli1 p =
      (1 : ℂ) • ∑ p : Fin 4, z2Eval (f p) • (matSdg * pauli1 p * matSdgᴴ) := by
  simp only [sum_fin4, step1Sdg, conj_Sdg, one_smul, z2Neg, z2Eval_neg, smul_neg, neg_smul]
  abel

private lemma step1X_ok (f : Fin 4 → ℤ × ℤ) :
    ∑ p : Fin 4, z2Eval (step1X f p) • pauli1 p =
      (1 : ℂ) • ∑ p : Fin 4, z2Eval (f p) • (matX * pauli1 p * matXᴴ) := by
  simp only [sum_fin4, step1X, conj_X, one_smul, z2Neg, z2Eval_neg, smul_neg, neg_smul]

private lemma step1Z_ok (f : Fin 4 → ℤ × ℤ) :
    ∑ p : Fin 4, z2Eval (step1Z f p) • pauli1 p =
      (1 : ℂ) • ∑ p : Fin 4, z2Eval (f p) • (matZ * pauli1 p * matZᴴ) := by
  simp only [sum_fin4, step1Z, conj_Z, one_smul, z2Neg, z2Eval_neg, smul_neg, neg_smul]

private lemma step1T_ok (f : Fin 4 → ℤ × ℤ) :
    ∑ p : Fin 4, z2Eval (step1T f p) • pauli1 p =
      (Real.sqrt 2 : ℂ) • ∑ p : Fin 4, z2Eval (f p) • (matT * pauli1 p * matTᴴ) := by
  simp only [sum_fin4, smul_add]
  have hmul : ∀ p : Fin 4,
      (Real.sqrt 2 : ℂ) • (z2Eval (f p) • (matT * pauli1 p * matTᴴ)) =
        z2Eval (f p) • ((Real.sqrt 2 : ℂ) • (matT * pauli1 p * matTᴴ)) := fun p =>
    smul_comm _ _ _
  simp only [hmul, conj_T, step1T, z2MulS2, z2Sub, z2Add, z2Eval_mulSqrt2, z2Eval_sub, z2Eval_add,
    smul_smul, mul_comm (z2Eval _) (Real.sqrt 2 : ℂ), smul_add, smul_neg, add_smul, sub_smul]
  abel

private lemma step1Tdg_ok (f : Fin 4 → ℤ × ℤ) :
    ∑ p : Fin 4, z2Eval (step1Tdg f p) • pauli1 p =
      (Real.sqrt 2 : ℂ) • ∑ p : Fin 4, z2Eval (f p) • (matTdg * pauli1 p * matTdgᴴ) := by
  simp only [sum_fin4, smul_add]
  have hmul : ∀ p : Fin 4,
      (Real.sqrt 2 : ℂ) • (z2Eval (f p) • (matTdg * pauli1 p * matTdgᴴ)) =
        z2Eval (f p) • ((Real.sqrt 2 : ℂ) • (matTdg * pauli1 p * matTdgᴴ)) := fun p =>
    smul_comm _ _ _
  simp only [hmul, conj_Tdg, step1Tdg, z2MulS2, z2Sub, z2Add, z2Eval_mulSqrt2, z2Eval_sub,
    z2Eval_add, smul_smul, mul_comm (z2Eval _) (Real.sqrt 2 : ℂ), smul_add, smul_sub,
    sub_smul, add_smul]
  abel

/-- Generic reindexing lemma for involutive signed-permutation 2-qubit Cliffords (`CNOT`, `CZ`). -/
private lemma evalVec_signed_invol
    (m : Fin 4 × Fin 4 → Bool × Fin 4 × Fin 4)
    (hm_inv : ∀ p, (m (m p).2).2 = p)
    (hm_sgn : ∀ p, (m (m p).2).1 = (m p).1)
    (v : PVec) :
    evalVec (fun p0 p1 =>
      let r := m (p0, p1)
      if r.1 then z2Neg (v r.2.1 r.2.2) else v r.2.1 r.2.2) =
    ∑ p0 : Fin 4, ∑ p1 : Fin 4,
      z2Eval (v p0 p1) • ((if (m (p0, p1)).1 then (-1 : ℂ) else 1) •
        pauli2 (m (p0, p1)).2.1 (m (p0, p1)).2.2) := by
  let e : Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 :=
    { toFun := fun p => (m p).2
      invFun := fun p => (m p).2
      left_inv := hm_inv
      right_inv := hm_inv }
  unfold evalVec
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hinv : (m (m p).2).2 = p := hm_inv p
  have hsgn : (m (m p).2).1 = (m p).1 := hm_sgn p
  simp only [e, Equiv.coe_fn_mk, hinv, hsgn]
  cases h : (m p).1 <;> simp [z2Neg, z2Eval_neg]

private lemma evalVec_stepGate (g : Gate 2) (v : PVec) :
    evalVec (stepGate g v) =
      (if g.isT then (Real.sqrt 2 : ℂ) else 1) • (g.mat * evalVec v * g.matᴴ) := by
  cases g with
  | H q =>
    simp only [stepGate, Gate.mat, Gate.isT, Bool.false_eq_true, ↓reduceIte]
    fin_cases q
    · exact evalVec_step1_axis0 matH 1 step1H step1H_ok v
    · exact evalVec_step1_axis1 matH 1 step1H step1H_ok v
  | S q =>
    simp only [stepGate, Gate.mat, Gate.isT, Bool.false_eq_true, ↓reduceIte]
    fin_cases q
    · exact evalVec_step1_axis0 matS 1 step1S step1S_ok v
    · exact evalVec_step1_axis1 matS 1 step1S step1S_ok v
  | Sdg q =>
    simp only [stepGate, Gate.mat, Gate.isT, Bool.false_eq_true, ↓reduceIte]
    fin_cases q
    · exact evalVec_step1_axis0 matSdg 1 step1Sdg step1Sdg_ok v
    · exact evalVec_step1_axis1 matSdg 1 step1Sdg step1Sdg_ok v
  | X q =>
    simp only [stepGate, Gate.mat, Gate.isT, Bool.false_eq_true, ↓reduceIte]
    fin_cases q
    · exact evalVec_step1_axis0 matX 1 step1X step1X_ok v
    · exact evalVec_step1_axis1 matX 1 step1X step1X_ok v
  | Z q =>
    simp only [stepGate, Gate.mat, Gate.isT, Bool.false_eq_true, ↓reduceIte]
    fin_cases q
    · exact evalVec_step1_axis0 matZ 1 step1Z step1Z_ok v
    · exact evalVec_step1_axis1 matZ 1 step1Z step1Z_ok v
  | T q =>
    simp only [stepGate, Gate.mat, Gate.isT, ↓reduceIte]
    fin_cases q
    · exact evalVec_step1_axis0 matT (Real.sqrt 2 : ℂ) step1T step1T_ok v
    · exact evalVec_step1_axis1 matT (Real.sqrt 2 : ℂ) step1T step1T_ok v
  | Tdg q =>
    simp only [stepGate, Gate.mat, Gate.isT, ↓reduceIte]
    fin_cases q
    · exact evalVec_step1_axis0 matTdg (Real.sqrt 2 : ℂ) step1Tdg step1Tdg_ok v
    · exact evalVec_step1_axis1 matTdg (Real.sqrt 2 : ℂ) step1Tdg step1Tdg_ok v
  | CNOT c t =>
    simp only [stepGate, Gate.mat, Gate.isT, Bool.false_eq_true, ↓reduceIte, one_smul]
    fin_cases c <;> fin_cases t <;> dsimp
    · simp [controlled_self]
    · rw [conj_evalVec]
      simp only [conj_cnot01]
      exact evalVec_signed_invol (fun p => cnot01Map p.1 p.2) (by decide) (by decide) v
    · rw [conj_evalVec]
      simp only [conj_cnot10]
      exact evalVec_signed_invol
        (fun p => let r := cnot01Map p.2 p.1; (r.1, r.2.2, r.2.1))
        (by decide) (by decide) v
    · simp [controlled_self]
  | CZ c t =>
    simp only [stepGate, Gate.mat, Gate.isT, Bool.false_eq_true, ↓reduceIte, one_smul]
    fin_cases c <;> fin_cases t <;> dsimp
    · simp [controlled_self]
    · rw [conj_evalVec]
      simp only [conj_cz01]
      exact evalVec_signed_invol (fun p => cz01Map p.1 p.2) (by decide) (by decide) v
    · rw [conj_evalVec]
      simp only [conj_cz10]
      exact evalVec_signed_invol (fun p => cz01Map p.1 p.2) (by decide) (by decide) v
    · simp [controlled_self]

private def simCircuit (C : Circuit 2) (v : PVec) : PVec :=
  C.foldl (fun w g => stepGate g w) v

private lemma evalVec_simCircuit (C : Circuit 2) (v : PVec) :
    evalVec (simCircuit C v) =
      (Real.sqrt 2 : ℂ) ^ C.tCount • (C.mat * evalVec v * C.matᴴ) := by
  induction C using List.reverseRecOn with
  | nil => simp [simCircuit, Circuit.mat, Circuit.tCount]
  | append_singleton C g ih =>
    have hsim : simCircuit (C ++ [g]) v = stepGate g (simCircuit C v) := by
      simp [simCircuit, List.foldl_append]
    rw [hsim, evalVec_stepGate, ih, circuit_mat_append, circuit_tCount_append]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    cases g.isT
    · simp
    · simp [pow_succ, mul_comm]

/-! #### Extracting the `I ⊗ X` coefficient -/

private noncomputable def coeffIX (M : Op 2) : ℂ :=
  (M ![0, 0] ![0, 1] + M ![0, 1] ![0, 0] + M ![1, 0] ![1, 1] + M ![1, 1] ![1, 0]) / 4

private lemma coeffIX_add (M N : Op 2) : coeffIX (M + N) = coeffIX M + coeffIX N := by
  simp only [coeffIX, Matrix.add_apply]; ring

private lemma coeffIX_smul (c : ℂ) (M : Op 2) : coeffIX (c • M) = c * coeffIX M := by
  simp only [coeffIX, Matrix.smul_apply, smul_eq_mul]; ring

private lemma coeffIX_pauli2 (p0 p1 : Fin 4) :
    coeffIX (pauli2 p0 p1) = if p0 = 0 ∧ p1 = 1 then 1 else 0 := by
  fin_cases p0 <;> fin_cases p1 <;>
    simp [coeffIX, pauli2, kron2, pauli1, matX, matY, matZ, Matrix.one_apply] <;> ring

private lemma coeffIX_evalVec (v : PVec) : coeffIX (evalVec v) = z2Eval (v 0 1) := by
  simp only [evalVec, sum_fin4, coeffIX_add, coeffIX_smul, coeffIX_pauli2]
  norm_num

private def vecIZ : PVec := fun p0 p1 => if p0 = 0 ∧ p1 = 3 then (1, 0) else (0, 0)

private lemma sim_target_val : simCircuit targetCircuit vecIZ 0 1 = (0, -1) := by
  decide

private lemma not_neg_sqrt2_eq_two_z2Eval (c : ℤ × ℤ) :
    -(Real.sqrt 2 : ℂ) ≠ 2 * z2Eval c := by
  intro h
  have hre := congrArg Complex.re h
  simp only [z2Eval, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero, zero_mul] at hre
  have hlin : ((2 * c.2 + 1 : ℤ) : ℝ) * Real.sqrt 2 = ((-2 * c.1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hsq := congrArg (fun x : ℝ => x ^ 2) hlin
  rw [mul_pow, sqrt2_real_sq] at hsq
  have hint : (2 * c.2 + 1 : ℤ) ^ 2 * 2 = (-2 * c.1 : ℤ) ^ 2 := by
    exact_mod_cast hsq
  have hodd : (2 * c.2 + 1 : ℤ) ^ 2 = 2 * (c.1 ^ 2) := by linarith
  have hmod : (2 * c.2 + 1 : ℤ) ^ 2 = 4 * (c.2 ^ 2 + c.2) + 1 := by ring
  omega

private lemma target_tCount_ge_4 (C : Circuit 2) (hC : C.mat = targetCircuit.mat) :
    4 ≤ C.tCount := by
  by_contra hlt
  have hle : C.tCount ≤ 3 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
  have hT := congrArg coeffIX (evalVec_simCircuit targetCircuit vecIZ)
  rw [coeffIX_evalVec, sim_target_val, coeffIX_smul] at hT
  have hTcount : targetCircuit.tCount = 5 := rfl
  rw [hTcount] at hT
  have hEvalTarget : z2Eval (0, -1) = -(Real.sqrt 2 : ℂ) := by
    simp [z2Eval]
  rw [hEvalTarget] at hT
  have hCeq := congrArg coeffIX (evalVec_simCircuit C vecIZ)
  rw [coeffIX_evalVec, coeffIX_smul, hC] at hCeq
  have hexp : 5 = (3 - C.tCount) + 2 + C.tCount := by omega
  have hcomb : -(Real.sqrt 2 : ℂ) =
      2 * ((Real.sqrt 2 : ℂ) ^ (3 - C.tCount) * z2Eval (simCircuit C vecIZ 0 1)) := by
    calc -(Real.sqrt 2 : ℂ)
        = (Real.sqrt 2 : ℂ) ^ 5 * coeffIX (targetCircuit.mat * evalVec vecIZ * targetCircuit.matᴴ) := hT
      _ = (Real.sqrt 2 : ℂ) ^ ((3 - C.tCount) + 2 + C.tCount) *
            coeffIX (targetCircuit.mat * evalVec vecIZ * targetCircuit.matᴴ) := by rw [← hexp]
      _ = 2 * ((Real.sqrt 2 : ℂ) ^ (3 - C.tCount) *
            ((Real.sqrt 2 : ℂ) ^ C.tCount *
              coeffIX (targetCircuit.mat * evalVec vecIZ * targetCircuit.matᴴ))) := by
            rw [pow_add, pow_add, sqrt2_sq]; ring
      _ = 2 * ((Real.sqrt 2 : ℂ) ^ (3 - C.tCount) * z2Eval (simCircuit C vecIZ 0 1)) := by
            rw [← hCeq]
  rcases z2Eval_pow_sqrt2 (3 - C.tCount) (simCircuit C vecIZ 0 1) with ⟨c, hc⟩
  rw [hc] at hcomb
  exact not_neg_sqrt2_eq_two_z2Eval c hcomb

private lemma target_tCount_ne_4 (C : Circuit 2) (hC : C.mat = targetCircuit.mat) :
    C.tCount ≠ 4 := by
  intro h4
  have h1 := circuit_det_sq C
  have h2 := circuit_det_sq targetCircuit
  have hTcount : targetCircuit.tCount = 5 := rfl
  rw [hC, h4] at h1
  rw [hTcount] at h2
  have h3 : (-1 : ℂ) ^ 4 = (-1 : ℂ) ^ 5 := h1.symm.trans h2
  norm_num at h3

theorem main_proof :
    (fun k : ℕ =>
      let U := PEqualBQP.Circuit.mat ([.T 0, .H 1, .CNOT 1 0, .Tdg 0, .H 0, .T 1, .CNOT 0 1, .T 1, .S 0, .H 1, .Tdg 1] : PEqualBQP.Circuit 2);
      (∃ C : PEqualBQP.Circuit 2, C.mat = U ∧ C.tCount = k) ∧
      (∀ C : PEqualBQP.Circuit 2, C.mat = U → k ≤ C.tCount)) 5 := by
  refine ⟨⟨targetCircuit, rfl, rfl⟩, ?_⟩
  intro C hC
  have hge4 := target_tCount_ge_4 C hC
  have hne4 := target_tCount_ne_4 C hC
  omega

end PEqualBQP.Outside.L_deq_7_aux

theorem PEqualBQP.Outside.L_deq_7 :
    (fun k : ℕ =>
      let U := PEqualBQP.Circuit.mat ([.T 0, .H 1, .CNOT 1 0, .Tdg 0, .H 0, .T 1, .CNOT 0 1, .T 1, .S 0, .H 1, .Tdg 1] : PEqualBQP.Circuit 2);
      (∃ C : PEqualBQP.Circuit 2, C.mat = U ∧ C.tCount = k) ∧
      (∀ C : PEqualBQP.Circuit 2, C.mat = U → k ≤ C.tCount)) 5 :=
  PEqualBQP.Outside.L_deq_7_aux.main_proof
