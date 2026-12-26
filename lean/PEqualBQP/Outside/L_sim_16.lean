import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sim_16

open PEqualBQP

private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma inv_sqrt2_mul :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← sq, sqrt2_sq, one_div]

private lemma matH_mul_self : matH * matH = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matH, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [inv_sqrt2_mul]; norm_num
  · ring
  · ring
  · have hneg : -1 / (Real.sqrt 2 : ℂ) * (-1 / (Real.sqrt 2 : ℂ)) =
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by ring
    rw [hneg, inv_sqrt2_mul]; norm_num

private lemma matSdg_mul_matS : matSdg * matS = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matS, matSdg, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matS_mul_matSdg : matS * matSdg = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matS, matSdg, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matX_mul_self : matX * matX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matX, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matZ_mul_self : matZ * matZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matZ, Matrix.mul_apply, Fin.sum_univ_two]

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

private lemma onQubit_mul {n : ℕ} (q : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit q A * onQubit q B = onQubit q (A * B) := by
  ext x y
  simp only [Matrix.mul_apply]
  by_cases hxy : ∀ j, j ≠ q → x j = y j
  · rw [sum_bits_eq_update q x]
    · have hx0 : ∀ j, j ≠ q → x j = Function.update x q 0 j := fun j hj => by simp [hj]
      have hx1 : ∀ j, j ≠ q → x j = Function.update x q 1 j := fun j hj => by simp [hj]
      have hy0 : ∀ j, j ≠ q → Function.update x q 0 j = y j := fun j hj => by simp [hj, hxy j hj]
      have hy1 : ∀ j, j ≠ q → Function.update x q 1 j = y j := fun j hj => by simp [hj, hxy j hj]
      simp only [onQubit, Matrix.of_apply, Function.update_self, Matrix.mul_apply, Fin.sum_univ_two]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx0), ite_eq_left_of_eq_true _ _ (eq_true hy0),
          ite_eq_left_of_eq_true _ _ (eq_true hx1), ite_eq_left_of_eq_true _ _ (eq_true hy1),
          ite_eq_left_of_eq_true _ _ (eq_true hxy)]
    · intro z hz
      have hxz : ¬ ∀ j, j ≠ q → x j = z j := fun h => hz fun j hj => (h j hj).symm
      simp [onQubit, hxz]
  · simp only [onQubit, Matrix.of_apply, hxy, ite_false]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hxz : ∀ j, j ≠ q → x j = z j
    · have hzy : ¬ ∀ j, j ≠ q → z j = y j := fun h =>
        hxy (fun j hj => (hxz j hj).trans (h j hj))
      simp [hzy]
    · simp [hxz]

private lemma onQubit_one {n : ℕ} (q : Fin n) : onQubit q 1 = (1 : Op n) := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ite_false]
    by_cases hall : ∀ j, j ≠ q → x j = y j
    · have hne : x q ≠ y q := by
        intro hq; apply hxy; funext j
        by_cases hj : j = q
        · subst hj; exact hq
        · exact hall j hj
      simp [hne]
    · simp [hall]

private lemma controlled_mul {n : ℕ} (c t : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    controlled c t A * controlled c t B = controlled c t (A * B) := by
  by_cases hct : c = t
  · subst hct
    have h1 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, controlled c c M = 1 := fun M => by
      ext x y; simp [controlled, Matrix.one_apply]
    rw [h1 A, h1 B, h1 (A * B), mul_one]
  · ext x y
    simp only [Matrix.mul_apply]
    by_cases hx : x c = 0
    · rw [Finset.sum_eq_single x]
      · simp [controlled, hct, hx]
      · intro z _ hzx
        simp [controlled, hct, hx, Ne.symm hzx]
      · intro h; exact absurd (Finset.mem_univ x) h
    · have hentry := congrFun (congrFun (onQubit_mul t A B) x) y
      simp only [Matrix.mul_apply] at hentry
      have hsum :
          ∑ z : Bits n, controlled c t A x z * controlled c t B z y =
            ∑ z : Bits n, onQubit t A x z * onQubit t B z y := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hzc : z c = 0
        · have hnot : ¬ ∀ j, j ≠ t → x j = z j := fun h => hx ((h c hct).trans hzc)
          simp [controlled, onQubit, hct, hx, hzc, hnot]
        · simp [controlled, onQubit, hct, hx, hzc]
      rw [hsum, hentry]
      simp [controlled, onQubit, hct, hx]

private lemma controlled_one {n : ℕ} (c t : Fin n) : controlled c t 1 = (1 : Op n) := by
  ext x y
  simp only [controlled, Matrix.of_apply, Matrix.one_apply]
  by_cases hct : c = t
  · simp [hct]
  · simp only [hct, ite_false]
    by_cases hx : x c = 0
    · simp [hx]
    · simp only [hx, ite_false]
      have h1 := congrFun (congrFun (onQubit_one t) x) y
      simpa [onQubit, Matrix.one_apply] using h1

private def invGate {n : ℕ} : Gate n → Gate n
  | .S q => .Sdg q
  | .Sdg q => .S q
  | .T q => .Tdg q
  | .Tdg q => .T q
  | g => g

private lemma invGate_isT {n : ℕ} (g : Gate n) : (invGate g).isT = g.isT := by
  cases g <;> rfl

private lemma clifford_gate_inv_mul {n : ℕ} (g : Gate n) (hg : g.isT = false) :
    (invGate g).mat * g.mat = 1 := by
  cases g with
  | H q => simp [invGate, Gate.mat, onQubit_mul, matH_mul_self, onQubit_one]
  | S q => simp [invGate, Gate.mat, onQubit_mul, matSdg_mul_matS, onQubit_one]
  | Sdg q => simp [invGate, Gate.mat, onQubit_mul, matS_mul_matSdg, onQubit_one]
  | T q => simp [Gate.isT] at hg
  | Tdg q => simp [Gate.isT] at hg
  | X q => simp [invGate, Gate.mat, onQubit_mul, matX_mul_self, onQubit_one]
  | Z q => simp [invGate, Gate.mat, onQubit_mul, matZ_mul_self, onQubit_one]
  | CNOT c t => simp [invGate, Gate.mat, controlled_mul, matX_mul_self, controlled_one]
  | CZ c t => simp [invGate, Gate.mat, controlled_mul, matZ_mul_self, controlled_one]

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

private lemma circuit_out_append {n : ℕ} (C₁ C₂ : Circuit n) :
    Circuit.out (C₁ ++ C₂) = (Circuit.mat C₂).mulVec (Circuit.out C₁) := by
  unfold Circuit.out
  rw [circuit_mat_append, ← Matrix.mulVec_mulVec]

private lemma clifford_inv_isClifford {n : ℕ} (C : Circuit n) (hC : C.IsClifford) :
    Circuit.IsClifford (C.reverse.map invGate) := by
  intro a ha
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
  rw [invGate_isT]
  exact hC g (List.mem_reverse.mp hg)

private lemma clifford_inv_mul {n : ℕ} (C : Circuit n) (hC : C.IsClifford) :
    Circuit.mat (C.reverse.map invGate) * Circuit.mat C = 1 := by
  induction C with
  | nil => simp [Circuit.mat]
  | cons g rest ih =>
    have hg : g.isT = false := hC g List.mem_cons_self
    have hrest : Circuit.IsClifford rest := fun a ha => hC a (List.mem_cons_of_mem _ ha)
    rw [List.reverse_cons, List.map_append, List.map_singleton,
      circuit_mat_append, circuit_mat_cons g rest]
    have hsingle : Circuit.mat [invGate g] = (invGate g).mat := by
      simp [Circuit.mat]
    rw [hsingle, Matrix.mul_assoc, ← Matrix.mul_assoc (Circuit.mat (rest.reverse.map invGate)),
      ih hrest, one_mul, clifford_gate_inv_mul g hg]

private lemma stabilizer_apply_clifford {n : ℕ} (C : Circuit n) (hC : C.IsClifford)
    {φ : Amp n} (hφ : IsStabilizerState φ) :
    IsStabilizerState ((Circuit.mat C).mulVec φ) := by
  obtain ⟨C₀, hC₀, rfl⟩ := hφ
  refine ⟨C₀ ++ C, ?_, (circuit_out_append C₀ C).symm⟩
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hC₀ g h
  · exact hC g h

private lemma mulVec_sum_smul {n k : ℕ} (M : Op n) (a : Fin k → ℂ) (φ : Fin k → Amp n) :
    M.mulVec (∑ j, a j • φ j) = ∑ j, a j • M.mulVec (φ j) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro y _
  ring

private lemma stabRankLE_clifford_smul {n k : ℕ} (C : Circuit n) (hC : C.IsClifford)
    (c : ℂ) {v : Amp n} (hv : StabRankLE v k) :
    StabRankLE (c • (Circuit.mat C).mulVec v) k := by
  obtain ⟨a, φ, hφ, rfl⟩ := hv
  refine ⟨fun j => c * a j, fun j => (Circuit.mat C).mulVec (φ j),
    fun j => stabilizer_apply_clifford C hC (hφ j), ?_⟩
  rw [mulVec_sum_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul]

private theorem main_proof :
    ∀ (n : ℕ) (C : Circuit n) (c : ℂ) (v : Amp n),
      C.IsClifford → c ≠ 0 →
        stabilizerRank (c • Matrix.mulVec (Circuit.mat C) v) = stabilizerRank v := by
  intro n C c v hC hc
  unfold stabilizerRank
  congr 1
  ext k
  constructor
  · intro hk
    let D : Circuit n := C.reverse.map invGate
    have hD : D.IsClifford := clifford_inv_isClifford C hC
    have hk' := stabRankLE_clifford_smul D hD c⁻¹ hk
    have hback : c⁻¹ • (Circuit.mat D).mulVec (c • (Circuit.mat C).mulVec v) = v := by
      rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
        Matrix.mulVec_mulVec, clifford_inv_mul C hC, Matrix.one_mulVec]
    simpa [hback] using hk'
  · intro hk
    exact stabRankLE_clifford_smul C hC c hk

end PEqualBQP.Outside.L_sim_16

theorem PEqualBQP.Outside.L_sim_16 :
    ∀ (n : ℕ) (C : PEqualBQP.Circuit n) (c : ℂ) (v : PEqualBQP.Amp n),
      PEqualBQP.Circuit.IsClifford C → c ≠ 0 →
        PEqualBQP.stabilizerRank (c • Matrix.mulVec (PEqualBQP.Circuit.mat C) v) = PEqualBQP.stabilizerRank v :=
  PEqualBQP.Outside.L_sim_16.main_proof
