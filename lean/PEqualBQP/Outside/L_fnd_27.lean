import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_fnd_27

-- A one-qubit phase gate stays diagonal on the full register.
private lemma phase_diag {n : ℕ} (q : Fin n) (z : ℂ) :
    onQubit q !![1, 0; 0, z] = Matrix.diagonal (fun x => if x q = 0 then 1 else z) := by
  have entry (i j : Fin 2) :
      (!![1, 0; 0, z] : Matrix (Fin 2) (Fin 2) ℂ) i j =
        if i = j then (if i = 0 then 1 else z) else 0 := by
    fin_cases i <;> fin_cases j <;> simp
  ext x y
  simp only [onQubit, Matrix.of_apply, entry, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst y
    simp
  · rw [ite_eq_right h]
    split
    · rename_i away
      apply ite_eq_right
      intro hq
      apply h
      funext j
      by_cases hj : j = q
      · subst j
        exact hq
      · exact away j hj
    · rfl

private lemma cz_diag :
    (Gate.CZ (1 : Fin 3) 2).mat = Matrix.diagonal (fun x =>
      if x 1 = 0 then (1 : ℂ) else if x 2 = 0 then 1 else -1) := by
  ext x y
  simp only [Gate.mat, controlled, Matrix.of_apply, Matrix.diagonal_apply,
    ite_eq_right (by decide : (1 : Fin 3) ≠ 2)]
  by_cases hx : x 1 = 0
  · simp [hx]
  simp only [ite_eq_right hx]
  exact congrArg (fun M : Op 3 => M x y) (phase_diag 2 (-1))

private lemma all_ones (x : Bits 3) :
    x = (fun _ => 1) ↔ x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨a, b, c⟩
    funext j
    fin_cases j
    · exact a
    · exact b
    · exact c

end PEqualBQP.Outside.L_fnd_27

open PEqualBQP PEqualBQP.Outside.L_fnd_27

theorem PEqualBQP.Outside.L_fnd_27 :
    (∀ (n : ℕ) (q : Fin n),
      Circuit.mat [Gate.Tdg q, Gate.X q, Gate.T q] =
        (star omega) • Circuit.mat [Gate.X q, Gate.S q]) ∧
    (ccz * (Gate.X (0 : Fin 3)).mat * ccz =
      (Gate.X (0 : Fin 3)).mat * (Gate.CZ (1 : Fin 3) 2).mat) := by
  constructor
  · intro n q
    have phase : star omega * Complex.I = omega := by
      have h : star omega = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
        simp [omega, Complex.conj_ofReal]
        ring
      rw [h, div_mul_eq_mul_div, sub_mul, Complex.I_mul_I, omega]
      ring
    simp only [Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one, Gate.mat,
      matTdg, matT, matS, phase_diag]
    ext x y
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul]
    simp only [onQubit, Matrix.of_apply, smul_eq_mul]
    by_cases away : ∀ j, j ≠ q → x j = y j
    · rw [ite_eq_left away]
      generalize x q = a
      generalize y q = b
      fin_cases a <;> fin_cases b <;> simp [matX]
      exact phase.symm
    · simp [away]
  · rw [cz_diag]
    ext x y
    rw [ccz, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [all_ones, Gate.mat, onQubit, Matrix.of_apply]
    by_cases away : ∀ j, j ≠ (0 : Fin 3) → x j = y j
    · -- The two CCZ phases differ precisely when both untouched bits are one.
      rw [ite_eq_left away, away 1 (by decide), away 2 (by decide)]
      generalize x 0 = a
      generalize y 0 = b
      generalize y 1 = u
      generalize y 2 = v
      fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;> simp [matX]
    · simp [away]
