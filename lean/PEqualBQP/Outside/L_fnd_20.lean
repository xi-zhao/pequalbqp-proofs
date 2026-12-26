import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_20

open PEqualBQP

private def invGate {n : ℕ} (g : Gate n) : Gate n :=
  match g with
  | .S q => Gate.Sdg q
  | .Sdg q => Gate.S q
  | .T q => Gate.Tdg q
  | .Tdg q => Gate.T q
  | g' => g'

private lemma invGate_isT {n : ℕ} (g : Gate n) : (invGate g).isT = g.isT := by
  cases g <;> rfl

private lemma invCircuit_isClifford {n : ℕ} {C : Circuit n} (hC : Circuit.IsClifford C) :
    Circuit.IsClifford (C.reverse.map invGate) := by
  intro g' hg'
  rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
  rw [invGate_isT]
  exact hC g (List.mem_reverse.mp hg)

private lemma onQubit_conjTranspose {n : ℕ} (q : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.conjTranspose (onQubit q A) = onQubit q (Matrix.conjTranspose A) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, onQubit, Matrix.of_apply]
  by_cases h : ∀ j, j ≠ q → x j = y j
  · have h' : ∀ j, j ≠ q → y j = x j := fun j hj => (h j hj).symm
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : ¬ ∀ j, j ≠ q → y j = x j := fun hy => h (fun j hj => (hy j hj).symm)
    rw [ite_eq_right h', ite_eq_right h]; simp

private lemma controlled_conjTranspose {n : ℕ} (c t : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.conjTranspose (controlled c t A) = controlled c t (Matrix.conjTranspose A) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, controlled, Matrix.of_apply]
  by_cases hct : c = t
  · rw [ite_eq_left hct, ite_eq_left hct]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      rw [ite_eq_right hyx, ite_eq_right hxy]; simp
  · rw [ite_eq_right hct, ite_eq_right hct]
    by_cases hxc : x c = 0
    · rw [ite_eq_left hxc]
      by_cases hyc : y c = 0
      · rw [ite_eq_left hyc]
        by_cases hxy : x = y
        · subst hxy; simp
        · have hyx : y ≠ x := Ne.symm hxy
          rw [ite_eq_right hyx, ite_eq_right hxy]; simp
      · rw [ite_eq_right hyc]
        have hxy : x ≠ y := fun h => hyc (by rw [← h]; exact hxc)
        have hnot : ¬ ∀ j, j ≠ t → y j = x j := fun h => hyc ((h c hct).trans hxc)
        rw [ite_eq_right hnot, ite_eq_right hxy]; simp
    · rw [ite_eq_right hxc]
      by_cases hyc : y c = 0
      · rw [ite_eq_left hyc]
        have hyx : y ≠ x := fun h => hxc (by rw [← h]; exact hyc)
        have hnot : ¬ ∀ j, j ≠ t → x j = y j := fun h => hxc ((h c hct).trans hyc)
        rw [ite_eq_right hyx, ite_eq_right hnot]; simp
      · rw [ite_eq_right hyc]
        by_cases h : ∀ j, j ≠ t → x j = y j
        · have h' : ∀ j, j ≠ t → y j = x j := fun j hj => (h j hj).symm
          rw [ite_eq_left h', ite_eq_left h]
        · have h' : ¬ ∀ j, j ≠ t → y j = x j := fun hy => h (fun j hj => (hy j hj).symm)
          rw [ite_eq_right h', ite_eq_right h]; simp

private lemma matH_conjTranspose : Matrix.conjTranspose matH = matH := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matH, Matrix.conjTranspose_apply]

private lemma matS_conjTranspose : Matrix.conjTranspose matS = matSdg := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matS, matSdg, Matrix.conjTranspose_apply]

private lemma matSdg_conjTranspose : Matrix.conjTranspose matSdg = matS := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matS, matSdg, Matrix.conjTranspose_apply]

private lemma matT_conjTranspose : Matrix.conjTranspose matT = matTdg := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matT, matTdg, Matrix.conjTranspose_apply]

private lemma matTdg_conjTranspose : Matrix.conjTranspose matTdg = matT := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matT, matTdg, Matrix.conjTranspose_apply]

private lemma matX_conjTranspose : Matrix.conjTranspose matX = matX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matX, Matrix.conjTranspose_apply]

private lemma matZ_conjTranspose : Matrix.conjTranspose matZ = matZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matZ, Matrix.conjTranspose_apply]

private lemma gate_inv_mat {n : ℕ} (g : Gate n) :
    (invGate g).mat = Matrix.conjTranspose g.mat := by
  cases g with
  | H q => simp [invGate, Gate.mat, onQubit_conjTranspose, matH_conjTranspose]
  | S q => simp [invGate, Gate.mat, onQubit_conjTranspose, matS_conjTranspose]
  | Sdg q => simp [invGate, Gate.mat, onQubit_conjTranspose, matSdg_conjTranspose]
  | T q => simp [invGate, Gate.mat, onQubit_conjTranspose, matT_conjTranspose]
  | Tdg q => simp [invGate, Gate.mat, onQubit_conjTranspose, matTdg_conjTranspose]
  | X q => simp [invGate, Gate.mat, onQubit_conjTranspose, matX_conjTranspose]
  | Z q => simp [invGate, Gate.mat, onQubit_conjTranspose, matZ_conjTranspose]
  | CNOT c t => simp [invGate, Gate.mat, controlled_conjTranspose, matX_conjTranspose]
  | CZ c t => simp [invGate, Gate.mat, controlled_conjTranspose, matZ_conjTranspose]

private lemma foldl_mul_right {n : ℕ} (C : Circuit n) (M : Op n) :
    C.foldl (fun U g => g.mat * U) M = Circuit.mat C * M := by
  induction C generalizing M with
  | nil => simp [Circuit.mat]
  | cons g C ih =>
    simp only [Circuit.mat, List.foldl_cons, mul_one]
    rw [ih (g.mat * M), ih g.mat, Matrix.mul_assoc]

private lemma circuit_mat_append {n : ℕ} (C₁ C₂ : Circuit n) :
    Circuit.mat (C₁ ++ C₂) = Circuit.mat C₂ * Circuit.mat C₁ := by
  simp only [Circuit.mat, List.foldl_append]
  exact foldl_mul_right C₂ (Circuit.mat C₁)

private lemma circuit_mat_cons {n : ℕ} (g : Gate n) (C : Circuit n) :
    Circuit.mat (g :: C) = Circuit.mat C * g.mat := by
  simpa [Circuit.mat] using foldl_mul_right C g.mat

private lemma circuit_inv_mat {n : ℕ} (C : Circuit n) :
    Circuit.mat (C.reverse.map invGate) = Matrix.conjTranspose (Circuit.mat C) := by
  induction C with
  | nil =>
    simp [Circuit.mat]
  | cons g C ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton,
      circuit_mat_append, circuit_mat_cons g C, Matrix.conjTranspose_mul, ih]
    simp [Circuit.mat, gate_inv_mat]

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

private lemma circuit_mem_unitary {n : ℕ} (C : Circuit n) :
    Circuit.mat C ∈ Matrix.unitaryGroup (Bits n) ℂ :=
  foldl_mem_unitary C 1 (one_mem _)

private lemma clifford_inverse {n : ℕ} (C : Circuit n) (hC : Circuit.IsClifford C) :
    ∃ D : Circuit n,
      Circuit.IsClifford D ∧
      Circuit.mat D * Circuit.mat C = 1 ∧
      Circuit.mat C * Circuit.mat D = 1 := by
  refine ⟨C.reverse.map invGate, invCircuit_isClifford hC, ?_, ?_⟩
  · rw [circuit_inv_mat]
    exact Matrix.mem_unitaryGroup_iff'.mp (circuit_mem_unitary C)
  · rw [circuit_inv_mat]
    exact Matrix.mem_unitaryGroup_iff.mp (circuit_mem_unitary C)

end PEqualBQP.Outside.L_fnd_20

theorem PEqualBQP.Outside.L_fnd_20 :
    ∀ (n : ℕ) (C : PEqualBQP.Circuit n),
      PEqualBQP.Circuit.IsClifford C →
      ∃ D : PEqualBQP.Circuit n,
        PEqualBQP.Circuit.IsClifford D ∧
        PEqualBQP.Circuit.mat D * PEqualBQP.Circuit.mat C = 1 ∧
        PEqualBQP.Circuit.mat C * PEqualBQP.Circuit.mat D = 1 := by
  intro n C hC
  exact PEqualBQP.Outside.L_fnd_20.clifford_inverse C hC
