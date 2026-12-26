import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_21

open PEqualBQP

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma onQubit_diag_one_alpha {n : ℕ} (q : Fin n) (α : ℂ) :
    onQubit q !![1, 0; 0, α] =
      ((1 + α) / 2) • (1 : Op n) + ((1 - α) / 2) • (Gate.Z q).mat := by
  ext x y
  simp only [Gate.mat, onQubit, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    have hself : ∀ j, j ≠ q → x j = x j := fun _ _ => rfl
    rw [ite_eq_left hself, ite_eq_left rfl, ite_eq_left hself]
    rcases fin2_cases (x q) with hq | hq <;> simp [matZ, hq] <;> ring
  · rw [ite_eq_right hxy, mul_zero, zero_add]
    by_cases hall : ∀ j, j ≠ q → x j = y j
    · rw [ite_eq_left hall, ite_eq_left hall]
      have hqne : x q ≠ y q := by
        intro hq
        apply hxy
        funext j
        by_cases hj : j = q
        · subst hj; exact hq
        · exact hall j hj
      rcases fin2_cases (x q) with hx0 | hx1 <;> rcases fin2_cases (y q) with hy0 | hy1
      · exact absurd (hx0.trans hy0.symm) hqne
      · simp [matZ, hx0, hy1]
      · simp [matZ, hx1, hy0]
      · exact absurd (hx1.trans hy1.symm) hqne
    · rw [ite_eq_right hall, ite_eq_right hall, mul_zero]

private lemma t_and_tdg_decomp {n : ℕ} (q : Fin n) :
    (Gate.T q).mat =
      ((1 + omega) / 2) • (1 : Op n) + ((1 - omega) / 2) • (Gate.Z q).mat ∧
    (Gate.Tdg q).mat =
      ((1 + star omega) / 2) • (1 : Op n) + ((1 - star omega) / 2) • (Gate.Z q).mat :=
  ⟨onQubit_diag_one_alpha q omega, onQubit_diag_one_alpha q (star omega)⟩

end PEqualBQP.Outside.L_fnd_21

theorem PEqualBQP.Outside.L_fnd_21 :
    ∀ (n : ℕ) (q : Fin n),
      (PEqualBQP.Gate.T q).mat =
        ((1 + PEqualBQP.omega) / 2) • (1 : PEqualBQP.Op n) +
        ((1 - PEqualBQP.omega) / 2) • (PEqualBQP.Gate.Z q).mat ∧
      (PEqualBQP.Gate.Tdg q).mat =
        ((1 + star PEqualBQP.omega) / 2) • (1 : PEqualBQP.Op n) +
        ((1 - star PEqualBQP.omega) / 2) • (PEqualBQP.Gate.Z q).mat := by
  intro n q
  exact PEqualBQP.Outside.L_fnd_21.t_and_tdg_decomp q
