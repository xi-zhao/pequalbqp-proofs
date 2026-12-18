import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sep_2

open PEqualBQP

private noncomputable def c : ℂ := 1 / (Real.sqrt 2 : ℂ)

private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma c_mul_c : c * c = 1 / 2 := by
  dsimp only [c]
  rw [div_mul_div_comm, one_mul, ← sq, sqrt2_sq]

private def sign (a : Fin 2) : ℂ := if a = 0 then 1 else -1

private def phase (b a : Fin 2) : ℂ := if b = 1 ∧ a = 1 then -1 else 1

private lemma phase_hadamard (b a : Fin 2) :
    phase b 0 + sign a * phase b 1 = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [phase, sign]

private lemma delta_hadamard (b a : Fin 2) :
    (if (0 : Fin 2) = b then (1 : ℂ) else 0) + sign a * (if (1 : Fin 2) = b then (1 : ℂ) else 0) =
      phase b a := by
  fin_cases a <;> fin_cases b <;> norm_num [phase, sign]

private lemma sum_bits_eq_update {n : ℕ} (q : Fin n) (x : Bits n) (f : Bits n → ℂ)
    (hf : ∀ z, (¬ ∀ j, j ≠ q → z j = x j) → f z = 0) :
    ∑ z : Bits n, f z = f (Function.update x q 0) + f (Function.update x q 1) := by
  have hne : Function.update x q 0 ≠ Function.update x q 1 := by
    intro h
    have hq := congrFun h q
    simp at hq
  rw [← Finset.sum_subset (Finset.subset_univ
    ({Function.update x q 0, Function.update x q 1} : Finset (Bits n)))]
  · exact Finset.sum_pair hne
  · intro z _ hz
    apply hf
    intro hall
    apply hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    generalize hzq : z q = a
    fin_cases a
    · left
      funext j
      by_cases hj : j = q
      · subst hj; simpa using hzq
      · rw [Function.update_of_ne hj]; exact hall j hj
    · right
      funext j
      by_cases hj : j = q
      · subst hj; simpa using hzq
      · rw [Function.update_of_ne hj]; exact hall j hj

private lemma onQubit_mulVec {n : ℕ} (q : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Amp n) (x : Bits n) :
    Matrix.mulVec (onQubit q g) v x =
      g (x q) 0 * v (Function.update x q 0) + g (x q) 1 * v (Function.update x q 1) := by
  rw [Matrix.mulVec, dotProduct, sum_bits_eq_update q x]
  · have h0 : ∀ j, j ≠ q → x j = Function.update x q 0 j :=
      fun j hj => (Function.update_of_ne hj _ _).symm
    have h1 : ∀ j, j ≠ q → x j = Function.update x q 1 j :=
      fun j hj => (Function.update_of_ne hj _ _).symm
    simp only [onQubit, Matrix.of_apply, Function.update_self, ite_eq_left h0, ite_eq_left h1]
  · intro z hz
    have hxz : ¬ ∀ j, j ≠ q → x j = z j := fun h => hz (fun j hj => (h j hj).symm)
    simp [onQubit, hxz]

private lemma gateH_mulVec {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    Matrix.mulVec (Gate.H q).mat v x =
      c * (v (Function.update x q 0) + sign (x q) * v (Function.update x q 1)) := by
  change Matrix.mulVec (onQubit q matH) v x = _
  rw [onQubit_mulVec]
  generalize hxq : x q = a
  fin_cases a <;> simp [matH, c, sign] <;> ring

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma matZ_off_diag (a b : Fin 2) (h : a ≠ b) : matZ a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all [matZ]

private lemma gateZ_mulVec {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    Matrix.mulVec (Gate.Z q).mat v x = sign (x q) * v x := by
  change Matrix.mulVec (onQubit q matZ) v x = _
  rw [onQubit_mulVec]
  rcases fin2_cases (x q) with h0 | h1
  · have hupd : Function.update x q 0 = x := by rw [← h0]; exact Function.update_eq_self q x
    simp [h0, matZ, sign, hupd]
  · have hupd : Function.update x q 1 = x := by rw [← h1]; exact Function.update_eq_self q x
    simp [h1, matZ, sign, hupd]

private lemma gateCZ01_eq_diagonal :
    (Gate.CZ (0 : Fin 2) 1).mat =
      Matrix.diagonal (fun x : Bits 2 => if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) := by
  ext x y
  simp only [Gate.mat, controlled, Matrix.of_apply, Matrix.diagonal_apply]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [h01, ↓reduceIte]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    generalize hx0 : x 0 = a
    generalize hx1 : x 1 = b
    fin_cases a <;> fin_cases b <;> simp [matZ]
  · simp only [hxy, ↓reduceIte]
    by_cases hx0 : x 0 = 0
    · simp [hx0]
    · simp only [hx0, ↓reduceIte]
      by_cases hall : ∀ j : Fin 2, j ≠ 1 → x j = y j
      · have hne1 : x 1 ≠ y 1 := by
          intro heq
          apply hxy
          funext j
          fin_cases j
          · exact hall 0 (by decide)
          · exact heq
        rw [ite_eq_left hall]
        exact matZ_off_diag (x 1) (y 1) hne1
      · simp [hall]

private lemma gateCZ01_mulVec (v : Amp 2) (x : Bits 2) :
    Matrix.mulVec (Gate.CZ (0 : Fin 2) 1).mat v x =
      (if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) * v x := by
  rw [gateCZ01_eq_diagonal, Matrix.mulVec_diagonal]

private lemma bits2_eq_iff (x y : Bits 2) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1

private lemma ket0_2_eq (x : Bits 2) :
    ket0 2 x = if x 0 = 0 ∧ x 1 = 0 then (1 : ℂ) else 0 := by
  unfold ket0
  simp [bits2_eq_iff]

private lemma step1_H0 :
    Matrix.mulVec (Gate.H (0 : Fin 2)).mat (ket0 2) =
      fun x => if x 1 = 0 then c else 0 := by
  funext x
  rw [gateH_mulVec]
  simp only [ket0_2_eq, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    one_ne_zero, false_and, ↓reduceIte, mul_zero, add_zero, true_and]
  split_ifs <;> simp

private lemma step2_H1 :
    Matrix.mulVec (Gate.H (1 : Fin 2)).mat (fun x => if x 1 = 0 then c else 0) =
      fun _ => (1 / 2 : ℂ) := by
  funext x
  rw [gateH_mulVec]
  simp [c_mul_c]

private lemma step3_oracle (m : Bits 2) :
    Matrix.mulVec (phaseOracle (fun x => decide (x = m))) (fun _ => (1 / 2 : ℂ)) =
      fun x => (1 / 2 : ℂ) - if x 0 = m 0 ∧ x 1 = m 1 then 1 else 0 := by
  funext x
  rw [phaseOracle, Matrix.mulVec_diagonal]
  simp only [decide_eq_true_eq, bits2_eq_iff]
  split_ifs <;> norm_num

private lemma step4_H0 (m : Bits 2) :
    Matrix.mulVec (Gate.H (0 : Fin 2)).mat
        (fun x => (1 / 2 : ℂ) - if x 0 = m 0 ∧ x 1 = m 1 then 1 else 0) =
      fun x => (if x 0 = 0 then c else 0) - if x 1 = m 1 then c * phase (m 0) (x 0) else 0 := by
  funext x
  rw [gateH_mulVec]
  simp only [Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have h1 : c * ((1 / 2 : ℂ) + sign (x 0) * (1 / 2)) = if x 0 = 0 then c else 0 := by
    generalize hxq : x 0 = a
    fin_cases a
    · simp [sign]; ring
    · simp [sign]
  by_cases hx1 : x 1 = m 1
  · simp only [hx1, and_true, ↓reduceIte]
    have h2 :
        c * ((1 / 2 - if (0 : Fin 2) = m 0 then (1 : ℂ) else 0) +
          sign (x 0) * (1 / 2 - if (1 : Fin 2) = m 0 then (1 : ℂ) else 0)) =
        c * ((1 / 2 : ℂ) + sign (x 0) * (1 / 2)) -
          c * ((if (0 : Fin 2) = m 0 then (1 : ℂ) else 0) +
            sign (x 0) * (if (1 : Fin 2) = m 0 then (1 : ℂ) else 0)) := by ring
    rw [h2, h1, delta_hadamard]
  · simp only [hx1, and_false, ↓reduceIte, sub_zero]
    exact h1

private lemma step5_H1 (m : Bits 2) :
    Matrix.mulVec (Gate.H (1 : Fin 2)).mat
        (fun x => (if x 0 = 0 then c else 0) - if x 1 = m 1 then c * phase (m 0) (x 0) else 0) =
      fun x => (if x 0 = 0 ∧ x 1 = 0 then (1 : ℂ) else 0) -
        (1 / 2 : ℂ) * phase (m 0) (x 0) * phase (m 1) (x 1) := by
  funext x
  rw [gateH_mulVec]
  simp only [Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hpart1 :
      c * ((if x 0 = 0 then c else 0) + sign (x 1) * (if x 0 = 0 then c else 0)) =
        if x 0 = 0 ∧ x 1 = 0 then (1 : ℂ) else 0 := by
    generalize hx0 : x 0 = a
    generalize hx1 : x 1 = b
    fin_cases a <;> fin_cases b <;> simp [sign]
    calc c * (c + c) = (c * c) * 2 := by ring
      _ = (1 / 2 : ℂ) * 2 := by rw [c_mul_c]
      _ = 1 := by norm_num
  have hpart2 :
      c * ((if (0 : Fin 2) = m 1 then c * phase (m 0) (x 0) else 0) +
          sign (x 1) * (if (1 : Fin 2) = m 1 then c * phase (m 0) (x 0) else 0)) =
        (1 / 2 : ℂ) * phase (m 0) (x 0) * phase (m 1) (x 1) := by
    have hsplit :
        (if (0 : Fin 2) = m 1 then c * phase (m 0) (x 0) else 0) +
          sign (x 1) * (if (1 : Fin 2) = m 1 then c * phase (m 0) (x 0) else 0) =
        c * phase (m 0) (x 0) *
          ((if (0 : Fin 2) = m 1 then (1 : ℂ) else 0) +
            sign (x 1) * (if (1 : Fin 2) = m 1 then (1 : ℂ) else 0)) := by
      split_ifs <;> ring
    rw [hsplit, delta_hadamard]
    calc c * (c * phase (m 0) (x 0) * phase (m 1) (x 1))
        = (c * c) * phase (m 0) (x 0) * phase (m 1) (x 1) := by ring
      _ = (1 / 2 : ℂ) * phase (m 0) (x 0) * phase (m 1) (x 1) := by rw [c_mul_c]
  calc c * (((if x 0 = 0 then c else 0) - if (0 : Fin 2) = m 1 then c * phase (m 0) (x 0) else 0) +
          sign (x 1) * ((if x 0 = 0 then c else 0) -
            if (1 : Fin 2) = m 1 then c * phase (m 0) (x 0) else 0))
      = c * ((if x 0 = 0 then c else 0) + sign (x 1) * (if x 0 = 0 then c else 0)) -
          c * ((if (0 : Fin 2) = m 1 then c * phase (m 0) (x 0) else 0) +
            sign (x 1) * (if (1 : Fin 2) = m 1 then c * phase (m 0) (x 0) else 0)) := by ring
    _ = (if x 0 = 0 ∧ x 1 = 0 then (1 : ℂ) else 0) -
          (1 / 2 : ℂ) * phase (m 0) (x 0) * phase (m 1) (x 1) := by rw [hpart1, hpart2]

private lemma step6_ZZCZ (m : Bits 2) :
    Matrix.mulVec (Gate.CZ (0 : Fin 2) 1).mat
      (Matrix.mulVec (Gate.Z (1 : Fin 2)).mat
        (Matrix.mulVec (Gate.Z (0 : Fin 2)).mat
          (fun x => (if x 0 = 0 ∧ x 1 = 0 then (1 : ℂ) else 0) -
            (1 / 2 : ℂ) * phase (m 0) (x 0) * phase (m 1) (x 1)))) =
      fun x => (1 / 2 : ℂ) * phase (m 0) (x 0) * phase (m 1) (x 1) := by
  funext x
  rw [gateCZ01_mulVec, gateZ_mulVec, gateZ_mulVec]
  generalize hx0 : x 0 = a
  generalize hx1 : x 1 = b
  fin_cases a <;> fin_cases b
  · simp [sign, phase]
    norm_num
  · simp [sign]
  · simp [sign]
  · simp [sign]

private lemma step7_H0 (m : Bits 2) :
    Matrix.mulVec (Gate.H (0 : Fin 2)).mat
        (fun x => (1 / 2 : ℂ) * phase (m 0) (x 0) * phase (m 1) (x 1)) =
      fun x => if x 0 = m 0 then c * phase (m 1) (x 1) else 0 := by
  funext x
  rw [gateH_mulVec]
  simp only [Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hfac :
      c * ((1 / 2 : ℂ) * phase (m 0) 0 * phase (m 1) (x 1) +
        sign (x 0) * ((1 / 2 : ℂ) * phase (m 0) 1 * phase (m 1) (x 1))) =
      c * (1 / 2 : ℂ) * (phase (m 0) 0 + sign (x 0) * phase (m 0) 1) * phase (m 1) (x 1) := by ring
  rw [hfac, phase_hadamard]
  split_ifs <;> ring

private lemma step8_H1 (m : Bits 2) :
    Matrix.mulVec (Gate.H (1 : Fin 2)).mat
        (fun x => if x 0 = m 0 then c * phase (m 1) (x 1) else 0) =
      fun x => if x 0 = m 0 ∧ x 1 = m 1 then (1 : ℂ) else 0 := by
  funext x
  rw [gateH_mulVec]
  simp only [Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  by_cases h0 : x 0 = m 0
  · simp only [h0, true_and, ↓reduceIte]
    have hfac :
        c * (c * phase (m 1) 0 + sign (x 1) * (c * phase (m 1) 1)) =
        (c * c) * (phase (m 1) 0 + sign (x 1) * phase (m 1) 1) := by ring
    rw [hfac, phase_hadamard, c_mul_c]
    split_ifs <;> norm_num
  · simp [h0]

private def groverCircuit : OCircuit 2 :=
  [some (.H 0), some (.H 1), none,
   some (.H 0), some (.H 1),
   some (.Z 0), some (.Z 1), some (.CZ 0 1),
   some (.H 0), some (.H 1)]

private lemma groverCircuit_queries : OCircuit.queries groverCircuit = 1 := rfl

private lemma groverCircuit_out (m : Bits 2) :
    Matrix.mulVec (OCircuit.mat (fun x => decide (x = m)) groverCircuit) (ket0 2) m = 1 := by
  simp only [groverCircuit, OCircuit.mat, List.foldl_cons, List.foldl_nil, mul_one,
    ← Matrix.mulVec_mulVec]
  rw [step1_H0, step2_H1, step3_oracle, step4_H0, step5_H1, step6_ZZCZ, step7_H0, step8_H1]
  simp

end PEqualBQP.Outside.L_sep_2

theorem PEqualBQP.Outside.L_sep_2 :
    ∃ C : PEqualBQP.OCircuit 2, PEqualBQP.OCircuit.queries C = 1 ∧
      ∀ m : PEqualBQP.Bits 2,
        Complex.normSq (Matrix.mulVec (PEqualBQP.OCircuit.mat (fun x => decide (x = m)) C) (PEqualBQP.ket0 2) m) = 1 := by
  refine ⟨PEqualBQP.Outside.L_sep_2.groverCircuit, PEqualBQP.Outside.L_sep_2.groverCircuit_queries, ?_⟩
  intro m
  rw [PEqualBQP.Outside.L_sep_2.groverCircuit_out m]
  norm_num
