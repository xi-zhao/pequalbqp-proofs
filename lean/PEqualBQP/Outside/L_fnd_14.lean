import Mathlib.Tactic.FinCases
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_14

open PEqualBQP

private def invGate {n : ℕ} (g : Gate n) : Gate n :=
  match g with
  | .S q => Gate.Sdg q
  | .Sdg q => Gate.S q
  | .T q => Gate.Tdg q
  | .Tdg q => Gate.T q
  | g' => g'

private lemma onQubit_conjTranspose {n : ℕ} (q : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.conjTranspose (onQubit q A) = onQubit q (Matrix.conjTranspose A) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, onQubit, Matrix.of_apply]
  by_cases h : ∀ j, j ≠ q → x j = y j
  · have h' : ∀ j, j ≠ q → y j = x j := fun j hj => (h j hj).symm
    rw [if_pos h', if_pos h]
  · have h' : ¬ ∀ j, j ≠ q → y j = x j := fun hy => h (fun j hj => (hy j hj).symm)
    rw [if_neg h', if_neg h]; simp

private lemma controlled_conjTranspose {n : ℕ} (c t : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.conjTranspose (controlled c t A) = controlled c t (Matrix.conjTranspose A) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, controlled, Matrix.of_apply]
  by_cases hct : c = t
  · rw [if_pos hct, if_pos hct]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      rw [if_neg hyx, if_neg hxy]; simp
  · rw [if_neg hct, if_neg hct]
    by_cases hxc : x c = 0
    · rw [if_pos hxc]
      by_cases hyc : y c = 0
      · rw [if_pos hyc]
        by_cases hxy : x = y
        · subst hxy; simp
        · have hyx : y ≠ x := Ne.symm hxy
          rw [if_neg hyx, if_neg hxy]; simp
      · rw [if_neg hyc]
        have hxy : x ≠ y := fun h => hyc (by rw [← h]; exact hxc)
        have hnot : ¬ ∀ j, j ≠ t → y j = x j := fun h => hyc ((h c hct).trans hxc)
        rw [if_neg hnot, if_neg hxy]; simp
    · rw [if_neg hxc]
      by_cases hyc : y c = 0
      · rw [if_pos hyc]
        have hyx : y ≠ x := fun h => hxc (by rw [← h]; exact hyc)
        have hnot : ¬ ∀ j, j ≠ t → x j = y j := fun h => hxc ((h c hct).trans hyc)
        rw [if_neg hyx, if_neg hnot]; simp
      · rw [if_neg hyc]
        by_cases h : ∀ j, j ≠ t → x j = y j
        · have h' : ∀ j, j ≠ t → y j = x j := fun j hj => (h j hj).symm
          rw [if_pos h', if_pos h]
        · have h' : ¬ ∀ j, j ≠ t → y j = x j := fun hy => h (fun j hj => (hy j hj).symm)
          rw [if_neg h', if_neg h]; simp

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

end PEqualBQP.Outside.L_fnd_14

theorem PEqualBQP.Outside.L_fnd_14 :
    ∀ (n : ℕ) (C : PEqualBQP.Circuit n),
      PEqualBQP.Circuit.mat
          (C.reverse.map
            (fun g : PEqualBQP.Gate n =>
              PEqualBQP.Gate.casesOn (motive := fun _ => PEqualBQP.Gate n) g
                PEqualBQP.Gate.H PEqualBQP.Gate.Sdg PEqualBQP.Gate.S
                PEqualBQP.Gate.Tdg PEqualBQP.Gate.T PEqualBQP.Gate.X
                PEqualBQP.Gate.Z PEqualBQP.Gate.CNOT PEqualBQP.Gate.CZ)) =
        Matrix.conjTranspose (PEqualBQP.Circuit.mat C) := by
  intro n C
  have hfun :
      (fun g : PEqualBQP.Gate n =>
        PEqualBQP.Gate.casesOn (motive := fun _ => PEqualBQP.Gate n) g
          PEqualBQP.Gate.H PEqualBQP.Gate.Sdg PEqualBQP.Gate.S
          PEqualBQP.Gate.Tdg PEqualBQP.Gate.T PEqualBQP.Gate.X
          PEqualBQP.Gate.Z PEqualBQP.Gate.CNOT PEqualBQP.Gate.CZ) =
        PEqualBQP.Outside.L_fnd_14.invGate := by
    funext g
    cases g <;> rfl
  rw [hfun]
  exact PEqualBQP.Outside.L_fnd_14.circuit_inv_mat C
