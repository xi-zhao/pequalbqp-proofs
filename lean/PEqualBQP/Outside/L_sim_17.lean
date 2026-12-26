import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sim_17

open PEqualBQP

private lemma circuit_out_snoc {n : ℕ} (C : Circuit n) (g : Gate n) :
    Circuit.out (C ++ [g]) = g.mat.mulVec (Circuit.out C) := by
  unfold Circuit.out
  have hmat : Circuit.mat (C ++ [g]) = g.mat * Circuit.mat C := by
    simp only [Circuit.mat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hmat, ← Matrix.mulVec_mulVec]

private lemma tCount_snoc {n : ℕ} (C : Circuit n) (g : Gate n) :
    Circuit.tCount (C ++ [g]) = Circuit.tCount C + if g.isT then 1 else 0 := by
  simp [Circuit.tCount, List.countP_append, List.countP_cons]

private lemma mulVec_sum_smul {n k : ℕ} (M : Op n) (c : Fin k → ℂ) (φ : Fin k → Amp n) :
    M.mulVec (∑ j, c j • φ j) = ∑ j, c j • M.mulVec (φ j) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro y _
  ring

private lemma stabRankLE_smul {n k : ℕ} (α : ℂ) {v : Amp n} (hv : StabRankLE v k) :
    StabRankLE (α • v) k := by
  obtain ⟨c, φ, hφ, rfl⟩ := hv
  refine ⟨fun j => α * c j, φ, hφ, ?_⟩
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul]

private lemma stabRankLE_add {n a b : ℕ} {u v : Amp n}
    (hu : StabRankLE u a) (hv : StabRankLE v b) :
    StabRankLE (u + v) (a + b) := by
  obtain ⟨c, φ, hφ, rfl⟩ := hu
  obtain ⟨d, ψ, hψ, rfl⟩ := hv
  refine ⟨Fin.addCases (motive := fun _ => ℂ) c d,
    Fin.addCases (motive := fun _ => Amp n) φ ψ, ?_, ?_⟩
  · intro j
    induction j using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left]
      exact hφ i
    | right i =>
      rw [Fin.addCases_right]
      exact hψ i
  · rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]

private lemma stabRankLE_clifford_gate {n k : ℕ} (g : Gate n) (hg : g.isT = false)
    {v : Amp n} (hv : StabRankLE v k) :
    StabRankLE (g.mat.mulVec v) k := by
  obtain ⟨c, φ, hφ, rfl⟩ := hv
  refine ⟨c, fun j => g.mat.mulVec (φ j), ?_, mulVec_sum_smul g.mat c φ⟩
  intro j
  obtain ⟨C₀, hC₀, hEq⟩ := hφ j
  refine ⟨C₀ ++ [g], ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hC₀ a h
    · rw [List.mem_singleton.mp h]; exact hg
  · dsimp only
    rw [hEq, circuit_out_snoc]

private lemma onQubit_add {n : ℕ} (q : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit q (A + B) = onQubit q A + onQubit q B := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

private lemma onQubit_smul {n : ℕ} (q : Fin n) (α : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit q (α • A) = α • onQubit q A := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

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
      simp [hall, hne]
    · simp [hall]

private lemma matT_decomp :
    matT = ((1 + omega) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 - omega) / 2) • matZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matT, matZ] <;> ring

private lemma matTdg_decomp :
    matTdg = ((1 + star omega) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 - star omega) / 2) • matZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matTdg, matZ] <;> ring

private lemma mulVec_T {n : ℕ} (q : Fin n) (v : Amp n) :
    (Gate.T q).mat.mulVec v =
      ((1 + omega) / 2) • v + ((1 - omega) / 2) • (Gate.Z q).mat.mulVec v := by
  change (onQubit q matT).mulVec v = _
  rw [matT_decomp, onQubit_add, onQubit_smul, onQubit_smul, onQubit_one,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

private lemma mulVec_Tdg {n : ℕ} (q : Fin n) (v : Amp n) :
    (Gate.Tdg q).mat.mulVec v =
      ((1 + star omega) / 2) • v + ((1 - star omega) / 2) • (Gate.Z q).mat.mulVec v := by
  change (onQubit q matTdg).mulVec v = _
  rw [matTdg_decomp, onQubit_add, onQubit_smul, onQubit_smul, onQubit_one,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

private theorem main_proof :
    ∀ (n : ℕ) (C : Circuit n), StabRankLE (Circuit.out C) (2 ^ Circuit.tCount C) := by
  intro n C
  induction C using List.reverseRecOn with
  | nil =>
    have hnil : Circuit.tCount ([] : Circuit n) = 0 := rfl
    rw [hnil, pow_zero]
    refine ⟨fun _ => 1, fun _ => Circuit.out ([] : Circuit n), ?_, by simp⟩
    intro _
    exact ⟨[], (fun _ hg => by cases hg), rfl⟩
  | append_singleton C g ih =>
    rw [circuit_out_snoc, tCount_snoc]
    cases hg : g.isT with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact stabRankLE_clifford_gate g hg ih
    | true =>
      simp only [↓reduceIte, pow_succ, mul_two]
      cases g with
      | T q =>
        rw [mulVec_T]
        exact stabRankLE_add (stabRankLE_smul _ ih)
          (stabRankLE_smul _ (stabRankLE_clifford_gate (Gate.Z q) rfl ih))
      | Tdg q =>
        rw [mulVec_Tdg]
        exact stabRankLE_add (stabRankLE_smul _ ih)
          (stabRankLE_smul _ (stabRankLE_clifford_gate (Gate.Z q) rfl ih))
      | H _ | S _ | Sdg _ | X _ | Z _ | CNOT _ _ | CZ _ _ =>
        simp [Gate.isT] at hg

end PEqualBQP.Outside.L_sim_17

theorem PEqualBQP.Outside.L_sim_17 :
    ∀ (n : ℕ) (C : PEqualBQP.Circuit n),
      PEqualBQP.StabRankLE (PEqualBQP.Circuit.out C) (2 ^ PEqualBQP.Circuit.tCount C) :=
  PEqualBQP.Outside.L_sim_17.main_proof
