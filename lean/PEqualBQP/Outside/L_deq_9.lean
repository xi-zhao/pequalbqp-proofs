-- PBQP found 948
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_deq_9

open PEqualBQP

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma omega_sq : omega ^ 2 = Complex.I := by
  unfold omega
  rw [div_pow, sqrt2_sq]
  have h1 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    ring_nf
    simp [Complex.I_sq]
  rw [h1]
  ring

private lemma omega_mul_star : omega * star omega = 1 := by
  have h1 : star omega = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    simp [omega, sub_eq_add_neg]
  rw [h1]
  unfold omega
  rw [div_mul_div_comm]
  have h2 : (1 + Complex.I) * (1 - Complex.I) = 2 := by
    ring_nf
    simp [Complex.I_sq]
    norm_num
  have h3 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    simpa only [pow_two] using sqrt2_sq
  rw [h2, h3]
  norm_num

private lemma star_mul_omega : star omega * omega = 1 := by
  rw [mul_comm]; exact omega_mul_star

private def cnot01 (x : Bits 2) : Bits 2 :=
  if x 0 = 0 then x else Function.update x 1 (1 - x 1)

private lemma cnot01_invol (x : Bits 2) : cnot01 (cnot01 x) = x := by
  unfold cnot01
  by_cases h0 : x 0 = 0
  · simp [h0]
  · simp only [h0, ite_false]
    have h0' : Function.update x 1 (1 - x 1) 0 = x 0 :=
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _
    rw [h0', if_neg h0]
    funext j
    fin_cases j
    · exact h0'
    · simp only [Function.update_self]
      rcases fin2_cases (x 1) with ha | ha <;> simp [ha]

private def permMat (f : Bits 2 → Bits 2) : Op 2 :=
  Matrix.of fun x y => if y = f x then 1 else 0

private lemma cnot01_mat : (Gate.CNOT (0 : Fin 2) 1).mat = permMat cnot01 := by
  ext x y
  simp only [Gate.mat, controlled, permMat, cnot01, Matrix.of_apply]
  have hne : (0 : Fin 2) ≠ 1 := by decide
  rw [if_neg hne]
  by_cases h0 : x 0 = 0
  · simp only [h0, ite_true]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  · simp only [h0, ite_false]
    by_cases hall : ∀ j : Fin 2, j ≠ 1 → x j = y j
    · rw [if_pos hall]
      rcases fin2_cases (x 1) with hx1 | hx1 <;> rcases fin2_cases (y 1) with hy1 | hy1
      · have hne' : y ≠ Function.update x 1 1 := by
          intro h; have := congrFun h 1; simp [hy1] at this
        simp [matX, hx1, hy1, hne']
      · have heq : y = Function.update x 1 1 := by
          funext j; fin_cases j
          · rw [Function.update_of_ne (by decide)]; exact (hall 0 (by decide)).symm
          · simp [hy1]
        simp [matX, hx1, hy1, heq]
      · have heq : y = Function.update x 1 0 := by
          funext j; fin_cases j
          · rw [Function.update_of_ne (by decide)]; exact (hall 0 (by decide)).symm
          · simp [hy1]
        simp [matX, hx1, hy1, heq]
      · have hne' : y ≠ Function.update x 1 0 := by
          intro h; have := congrFun h 1; simp [hy1] at this
        simp [matX, hx1, hy1, hne']
    · rw [if_neg hall]
      have hne' : y ≠ Function.update x 1 (1 - x 1) := by
        intro h; apply hall; intro j hj
        have := congrFun h j; rw [Function.update_of_ne hj] at this; exact this.symm
      simp [hne']

private lemma onQubit_diag (q : Fin 2) (a b : ℂ) :
    onQubit q !![a, 0; 0, b] = Matrix.diagonal (fun x : Bits 2 => if x q = 0 then a else b) := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.diagonal]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos (fun _ _ => rfl), if_pos rfl]
    rcases fin2_cases (x q) with h | h <;> simp [h]
  · rw [if_neg hxy]
    by_cases hall : ∀ j, j ≠ q → x j = y j
    · rw [if_pos hall]
      have hqne : x q ≠ y q := by
        intro hq; apply hxy; funext j; by_cases hj : j = q
        · subst hj; exact hq
        · exact hall j hj
      rcases fin2_cases (x q) with h0 | h1 <;> rcases fin2_cases (y q) with k0 | k1
      · exact absurd (h0.trans k0.symm) hqne
      · simp [h0, k1]
      · simp [h1, k0]
      · exact absurd (h1.trans k1.symm) hqne
    · rw [if_neg hall]

private lemma perm_diag_perm (d : Bits 2 → ℂ) :
    permMat cnot01 * Matrix.diagonal d * permMat cnot01 =
      Matrix.diagonal (fun x => d (cnot01 x)) := by
  ext x y
  rw [Matrix.mul_apply]
  have h1 : ∀ z, (permMat cnot01 * Matrix.diagonal d) x z =
      if z = cnot01 x then d (cnot01 x) else 0 := by
    intro z
    rw [Matrix.mul_apply, Finset.sum_eq_single (cnot01 x)]
    · simp only [permMat, Matrix.of_apply, ite_true, one_mul, Matrix.diagonal]
      by_cases h : cnot01 x = z
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro w _ hw
      simp [permMat, Matrix.of_apply, hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  simp only [permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (cnot01 x)]
  · simp only [ite_true, cnot01_invol, Matrix.diagonal]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  · intro z _ hz
    simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma controlled_matS_diag :
    controlled (0 : Fin 2) 1 matS =
      Matrix.diagonal (fun x : Bits 2 => if x 0 = 1 ∧ x 1 = 1 then Complex.I else 1) := by
  ext x y
  simp only [controlled, Matrix.of_apply, Matrix.diagonal]
  have hne : (0 : Fin 2) ≠ 1 := by decide
  rw [if_neg hne]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (x 1) with hx1 | hx1
    · simp [hx0, hx1]
    · simp [hx0, hx1]
    · simp [hx0, hx1, matS]
    · simp [hx0, hx1, matS]
  · rw [if_neg hxy]
    by_cases h0 : x 0 = 0
    · simp [h0, hxy]
    · rw [if_neg h0]
      by_cases hall : ∀ j : Fin 2, j ≠ 1 → x j = y j
      · rw [if_pos hall]
        have h1ne : x 1 ≠ y 1 := by
          intro h1; apply hxy; funext j; fin_cases j
          · exact hall 0 (by decide)
          · exact h1
        rcases fin2_cases (x 1) with hx1 | hx1 <;> rcases fin2_cases (y 1) with hy1 | hy1
        · exact absurd (hx1.trans hy1.symm) h1ne
        · simp [matS, hx1, hy1, hxy]
        · simp [matS, hx1, hy1, hxy]
        · exact absurd (hx1.trans hy1.symm) h1ne
      · rw [if_neg hall]; simp [hxy]

private lemma circuit_948_eq :
    Circuit.mat ([.T 0, .T 1, .CNOT 0 1, .Tdg 1, .CNOT 0 1] : Circuit 2) =
      controlled (0 : Fin 2) 1 matS := by
  simp only [Circuit.mat, List.foldl, mul_one]
  have hT0 : (Gate.T (0 : Fin 2)).mat = Matrix.diagonal (fun x : Bits 2 => if x 0 = 0 then 1 else omega) :=
    onQubit_diag 0 1 omega
  have hT1 : (Gate.T (1 : Fin 2)).mat = Matrix.diagonal (fun x : Bits 2 => if x 1 = 0 then 1 else omega) :=
    onQubit_diag 1 1 omega
  have hTdg1 : (Gate.Tdg (1 : Fin 2)).mat = Matrix.diagonal (fun x : Bits 2 => if x 1 = 0 then 1 else star omega) :=
    onQubit_diag 1 1 (star omega)
  rw [cnot01_mat, hT0, hT1, hTdg1, controlled_matS_diag]
  rw [show permMat cnot01 * (Matrix.diagonal (fun x : Bits 2 => if x 1 = 0 then 1 else star omega) *
        (permMat cnot01 * (Matrix.diagonal (fun x : Bits 2 => if x 1 = 0 then 1 else omega) *
          Matrix.diagonal (fun x : Bits 2 => if x 0 = 0 then 1 else omega)))) =
      (permMat cnot01 * Matrix.diagonal (fun x : Bits 2 => if x 1 = 0 then 1 else star omega) * permMat cnot01) *
        (Matrix.diagonal (fun x : Bits 2 => if x 1 = 0 then 1 else omega) *
          Matrix.diagonal (fun x : Bits 2 => if x 0 = 0 then 1 else omega))
      by simp [Matrix.mul_assoc]]
  rw [perm_diag_perm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1
  · simp [cnot01, h0, h1]
  · simp only [cnot01, h0, h1, ite_true, ite_false, one_mul, mul_one,
      (by decide : (1 : Fin 2) ≠ 0), (by decide : (0 : Fin 2) ≠ 1), and_false, false_and]
    exact star_mul_omega
  · simp only [cnot01, h0, h1, ite_true, ite_false, one_mul, mul_one,
      (by decide : (1 : Fin 2) ≠ 0), (by decide : (0 : Fin 2) ≠ 1), and_false, false_and,
      Function.update_self, sub_zero]
    exact star_mul_omega
  · simp [cnot01, h0, h1, ← pow_two, omega_sq]

end PEqualBQP.Outside.L_deq_9

theorem PEqualBQP.Outside.L_deq_9 :
    (fun i : ℕ => 512 ≤ i ∧ i < 1024 ∧ (let C : PEqualBQP.Circuit 2 := (List.range 5).map (fun j => let d := i / 4 ^ j % 4; if d = 0 then .T 0 else if d = 1 then .T 1 else if d = 2 then .Tdg 1 else .CNOT 0 1); C.mat = PEqualBQP.controlled (0 : Fin 2) 1 PEqualBQP.matS)) 948 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hlist :
      ((List.range 5).map (fun j =>
        let d := 948 / 4 ^ j % 4;
        if d = 0 then PEqualBQP.Gate.T (0 : Fin 2)
        else if d = 1 then .T 1
        else if d = 2 then .Tdg 1
        else .CNOT 0 1)) =
      ([.T 0, .T 1, .CNOT 0 1, .Tdg 1, .CNOT 0 1] : PEqualBQP.Circuit 2) := by
    decide
  dsimp only
  rw [hlist]
  exact PEqualBQP.Outside.L_deq_9.circuit_948_eq
