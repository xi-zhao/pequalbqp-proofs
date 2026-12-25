import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_15

open PEqualBQP

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private def IsDiagUnit {n : ℕ} (M : Op n) : Prop :=
  ∃ d : Bits n → ℂ, M = Matrix.diagonal d ∧ ∀ x, Complex.normSq (d x) = 1

private lemma isDiagUnit_one {n : ℕ} : IsDiagUnit (1 : Op n) := by
  refine ⟨fun _ => 1, ?_, fun _ => by simp⟩
  ext x y
  simp [Matrix.diagonal, Matrix.one_apply]

private lemma isDiagUnit_mul {n : ℕ} {A B : Op n}
    (hA : IsDiagUnit A) (hB : IsDiagUnit B) : IsDiagUnit (A * B) := by
  rcases hA with ⟨dA, rfl, hdA⟩
  rcases hB with ⟨dB, rfl, hdB⟩
  refine ⟨fun x => dA x * dB x, ?_, fun x => by rw [map_mul, hdA x, hdB x, mul_one]⟩
  rw [Matrix.diagonal_mul_diagonal]

private lemma normSq_omega : Complex.normSq omega = 1 := by
  unfold omega
  rw [map_div₀]
  have h1 : Complex.normSq (1 + Complex.I) = 2 := by
    simp [Complex.normSq_apply]
    norm_num
  have h2 : Complex.normSq (Real.sqrt 2 : ℂ) = 2 := by
    rw [Complex.normSq_ofReal]
    exact Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [h1, h2]
  norm_num

private lemma normSq_star_omega : Complex.normSq (star omega) = 1 := by
  change Complex.normSq ((starRingEnd ℂ) omega) = 1
  rw [Complex.normSq_conj]
  exact normSq_omega

private lemma onQubit_diag_isDiagUnit {n : ℕ} (q : Fin n) (a b : ℂ)
    (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1) :
    IsDiagUnit (onQubit q !![a, 0; 0, b]) := by
  refine ⟨fun x => if x q = 0 then a else b, ?_, ?_⟩
  · ext x y
    simp only [onQubit, Matrix.of_apply, Matrix.diagonal]
    by_cases hxy : x = y
    · subst hxy
      have hall : ∀ j, j ≠ q → x j = x j := fun _ _ => rfl
      rw [if_pos hall, if_pos rfl]
      rcases fin2_cases (x q) with h | h <;> simp [h]
    · rw [if_neg hxy]
      by_cases hall : ∀ j, j ≠ q → x j = y j
      · rw [if_pos hall]
        have hqne : x q ≠ y q := by
          intro hq; apply hxy; funext j
          by_cases hj : j = q
          · subst hj; exact hq
          · exact hall j hj
        rcases fin2_cases (x q) with h0 | h1 <;> rcases fin2_cases (y q) with k0 | k1
        · exact absurd (h0.trans k0.symm) hqne
        · simp [h0, k1]
        · simp [h1, k0]
        · exact absurd (h1.trans k1.symm) hqne
      · rw [if_neg hall]
  · intro x
    dsimp only
    split_ifs
    · exact ha
    · exact hb

private lemma controlled_matZ_isDiagUnit {n : ℕ} (c t : Fin n) :
    IsDiagUnit (controlled c t matZ) := by
  by_cases hct : c = t
  · subst hct
    have h1 : controlled c c matZ = 1 := by
      ext x y; simp [controlled, Matrix.one_apply]
    rw [h1]; exact isDiagUnit_one
  · refine ⟨fun x => if x c = 0 then 1 else if x t = 0 then 1 else -1, ?_, ?_⟩
    · ext x y
      simp only [controlled, Matrix.of_apply, Matrix.diagonal, hct, ite_false]
      by_cases hxy : x = y
      · subst hxy
        rw [if_pos rfl]
        by_cases hxc : x c = 0
        · simp [hxc]
        · have hall : ∀ j, j ≠ t → x j = x j := fun _ _ => rfl
          rw [if_neg hxc, if_neg hxc, if_pos hall]
          rcases fin2_cases (x t) with h | h <;> simp [matZ, h]
      · rw [if_neg hxy]
        by_cases hxc : x c = 0
        · rw [if_pos hxc, if_neg hxy]
        · rw [if_neg hxc]
          by_cases hall : ∀ j, j ≠ t → x j = y j
          · rw [if_pos hall]
            have htne : x t ≠ y t := by
              intro ht; apply hxy; funext j
              by_cases hj : j = t
              · subst hj; exact ht
              · exact hall j hj
            rcases fin2_cases (x t) with h0 | h1 <;> rcases fin2_cases (y t) with k0 | k1
            · exact absurd (h0.trans k0.symm) htne
            · simp [matZ, h0, k1, hxy]
            · simp [matZ, h1, k0, hxy]
            · exact absurd (h1.trans k1.symm) htne
          · rw [if_neg hall]; simp [hxy]
    · intro x
      dsimp only
      split_ifs <;> simp

private lemma gate_diag_isDiagUnit {n : ℕ} (g : Gate n)
    (hg : ∀ (q c t : Fin n), g ≠ Gate.H q ∧ g ≠ Gate.X q ∧ g ≠ Gate.CNOT c t) :
    IsDiagUnit g.mat := by
  cases g with
  | H q => exact absurd rfl (hg q q q).1
  | X q => exact absurd rfl (hg q q q).2.1
  | CNOT c t => exact absurd rfl (hg c c t).2.2
  | S q =>
    simpa [Gate.mat, matS] using
      onQubit_diag_isDiagUnit q 1 Complex.I (by simp) (by simp)
  | Sdg q =>
    simpa [Gate.mat, matSdg] using
      onQubit_diag_isDiagUnit q 1 (-Complex.I) (by simp) (by simp)
  | T q =>
    simpa [Gate.mat, matT] using
      onQubit_diag_isDiagUnit q 1 omega (by simp) normSq_omega
  | Tdg q =>
    simpa [Gate.mat, matTdg] using
      onQubit_diag_isDiagUnit q 1 (star omega) (by simp) normSq_star_omega
  | Z q =>
    simpa [Gate.mat, matZ] using
      onQubit_diag_isDiagUnit q 1 (-1) (by simp) (by simp)
  | CZ c t =>
    simpa [Gate.mat] using controlled_matZ_isDiagUnit c t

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

private lemma circuit_diag_isDiagUnit {n : ℕ} (D : Circuit n)
    (hD : ∀ g ∈ D, ∀ (q c t : Fin n), g ≠ Gate.H q ∧ g ≠ Gate.X q ∧ g ≠ Gate.CNOT c t) :
    IsDiagUnit (Circuit.mat D) := by
  induction D with
  | nil =>
    simpa [Circuit.mat] using isDiagUnit_one
  | cons g D ih =>
    have hcons : Circuit.mat (g :: D) = Circuit.mat D * g.mat := by
      simpa [Circuit.mat] using foldl_mul_right D g.mat
    rw [hcons]
    exact isDiagUnit_mul
      (ih (fun g' hg' => hD g' (List.mem_cons_of_mem g hg')))
      (gate_diag_isDiagUnit g (hD g (List.mem_cons_self ..)))

end PEqualBQP.Outside.L_fnd_15

theorem PEqualBQP.Outside.L_fnd_15 :
    ∀ (n : ℕ) (C D : PEqualBQP.Circuit n),
      (∀ g ∈ D, ∀ (q c t : Fin n),
        g ≠ PEqualBQP.Gate.H q ∧ g ≠ PEqualBQP.Gate.X q ∧ g ≠ PEqualBQP.Gate.CNOT c t) →
      ∀ x : PEqualBQP.Bits n,
        Complex.normSq (PEqualBQP.Circuit.out (C ++ D) x) =
          Complex.normSq (PEqualBQP.Circuit.out C x) := by
  intro n C D hD x
  rcases PEqualBQP.Outside.L_fnd_15.circuit_diag_isDiagUnit D hD with ⟨d, hdmat, hdnorm⟩
  unfold PEqualBQP.Circuit.out
  rw [PEqualBQP.Outside.L_fnd_15.circuit_mat_append, hdmat, ← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_diagonal, map_mul, hdnorm x, one_mul]
