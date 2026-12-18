import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sep_1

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

private lemma neg_one_pow_eq_ite (k : ℕ) :
    (if decide (k % 2 = 1) then (-1 : ℂ) else 1) = (-1 : ℂ) ^ k := by
  have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · conv_rhs => rw [hdiv, h0, add_zero, pow_mul]
    simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
    norm_num
  · conv_rhs => rw [hdiv, h1, pow_add, pow_mul]
    simp only [h1, decide_true, ↓reduceIte]
    norm_num

private lemma neg_one_pow_mul_eq_phase (b a : Fin 2) :
    (-1 : ℂ) ^ ((b : ℕ) * (a : ℕ)) = phase b a := by
  fin_cases b <;> fin_cases a <;> norm_num [phase]

private lemma phase_dot (s x : Bits 3) :
    (if dot s x then (-1 : ℂ) else 1) =
      phase (s 0) (x 0) * phase (s 1) (x 1) * phase (s 2) (x 2) := by
  unfold dot
  rw [neg_one_pow_eq_ite, Fin.sum_univ_three, pow_add, pow_add]
  simp only [neg_one_pow_mul_eq_phase]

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

private lemma ket0_3_eq (x : Bits 3) :
    ket0 3 x = if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 then (1 : ℂ) else 0 := by
  unfold ket0
  have hiff : x = 0 ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
    constructor
    · intro h; subst h; simp
    · rintro ⟨h0, h1, h2⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
  simp [hiff]

private lemma step1_H0 :
    Matrix.mulVec (Gate.H (0 : Fin 3)).mat (ket0 3) =
      fun x => if x 1 = 0 ∧ x 2 = 0 then c else 0 := by
  funext x
  rw [gateH_mulVec]
  simp only [ket0_3_eq, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
    one_ne_zero, false_and, ↓reduceIte, mul_zero, add_zero, true_and]
  split_ifs <;> simp

private lemma step2_H1 :
    Matrix.mulVec (Gate.H (1 : Fin 3)).mat (fun x => if x 1 = 0 ∧ x 2 = 0 then c else 0) =
      fun x => if x 2 = 0 then c * c else 0 := by
  funext x
  rw [gateH_mulVec]
  simp only [Function.update_self,
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
    one_ne_zero, false_and, ↓reduceIte, mul_zero, add_zero, true_and]
  split_ifs <;> simp

private lemma step3_H2 :
    Matrix.mulVec (Gate.H (2 : Fin 3)).mat (fun x => if x 2 = 0 then c * c else 0) =
      fun _ => c * (c * c) := by
  funext x
  rw [gateH_mulVec]
  simp

private lemma step4_oracle (s : Bits 3) :
    Matrix.mulVec (phaseOracle (dot s)) (fun _ => c * (c * c)) =
      fun x => (c * (c * c)) * phase (s 0) (x 0) * phase (s 1) (x 1) * phase (s 2) (x 2) := by
  funext x
  rw [phaseOracle, Matrix.mulVec_diagonal, phase_dot]
  ring

private lemma step5_H0 (s : Bits 3) :
    Matrix.mulVec (Gate.H (0 : Fin 3)).mat
        (fun x => (c * (c * c)) * phase (s 0) (x 0) * phase (s 1) (x 1) * phase (s 2) (x 2)) =
      fun x => if x 0 = s 0 then (c * c) * phase (s 1) (x 1) * phase (s 2) (x 2) else 0 := by
  funext x
  rw [gateH_mulVec]
  simp only [Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  have hfac :
      c * ((c * (c * c)) * phase (s 0) 0 * phase (s 1) (x 1) * phase (s 2) (x 2) +
        sign (x 0) * ((c * (c * c)) * phase (s 0) 1 * phase (s 1) (x 1) * phase (s 2) (x 2))) =
      (c * c) * (c * c) * (phase (s 0) 0 + sign (x 0) * phase (s 0) 1) *
        phase (s 1) (x 1) * phase (s 2) (x 2) := by ring
  rw [hfac, phase_hadamard, c_mul_c]
  split_ifs <;> ring

private lemma step6_H1 (s : Bits 3) :
    Matrix.mulVec (Gate.H (1 : Fin 3)).mat
        (fun x => if x 0 = s 0 then (c * c) * phase (s 1) (x 1) * phase (s 2) (x 2) else 0) =
      fun x => if x 0 = s 0 ∧ x 1 = s 1 then c * phase (s 2) (x 2) else 0 := by
  funext x
  rw [gateH_mulVec]
  simp only [Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  by_cases h0 : x 0 = s 0
  · simp only [h0, true_and, ↓reduceIte]
    have hfac :
        c * ((c * c) * phase (s 1) 0 * phase (s 2) (x 2) +
          sign (x 1) * ((c * c) * phase (s 1) 1 * phase (s 2) (x 2))) =
        c * (c * c) * (phase (s 1) 0 + sign (x 1) * phase (s 1) 1) * phase (s 2) (x 2) := by ring
    rw [hfac, phase_hadamard, c_mul_c]
    split_ifs <;> ring
  · simp [h0]

private lemma step7_H2 (s : Bits 3) :
    Matrix.mulVec (Gate.H (2 : Fin 3)).mat
        (fun x => if x 0 = s 0 ∧ x 1 = s 1 then c * phase (s 2) (x 2) else 0) =
      fun x => if x 0 = s 0 ∧ x 1 = s 1 ∧ x 2 = s 2 then (1 : ℂ) else 0 := by
  funext x
  rw [gateH_mulVec]
  simp only [Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  by_cases h01 : x 0 = s 0 ∧ x 1 = s 1
  · rcases h01 with ⟨h0, h1⟩
    simp only [h0, h1, true_and, ↓reduceIte]
    have hfac :
        c * (c * phase (s 2) 0 + sign (x 2) * (c * phase (s 2) 1)) =
        (c * c) * (phase (s 2) 0 + sign (x 2) * phase (s 2) 1) := by ring
    rw [hfac, phase_hadamard, c_mul_c]
    split_ifs <;> norm_num
  · have hnot : ¬ (x 0 = s 0 ∧ x 1 = s 1 ∧ x 2 = s 2) := fun ⟨h0, h1, _⟩ => h01 ⟨h0, h1⟩
    simp [h01, hnot]

private def bvCircuit : OCircuit 3 :=
  [some (.H 0), some (.H 1), some (.H 2), none, some (.H 0), some (.H 1), some (.H 2)]

private lemma bvCircuit_queries : OCircuit.queries bvCircuit = 1 := rfl

private lemma bvCircuit_out (s : Bits 3) :
    Matrix.mulVec (OCircuit.mat (dot s) bvCircuit) (ket0 3) s = 1 := by
  simp only [bvCircuit, OCircuit.mat, List.foldl_cons, List.foldl_nil, mul_one,
    ← Matrix.mulVec_mulVec]
  rw [step1_H0, step2_H1, step3_H2, step4_oracle, step5_H0, step6_H1, step7_H2]
  simp

end PEqualBQP.Outside.L_sep_1

theorem PEqualBQP.Outside.L_sep_1 :
    ∃ C : PEqualBQP.OCircuit 3, PEqualBQP.OCircuit.queries C = 1 ∧
      ∀ s : PEqualBQP.Bits 3,
        Complex.normSq (Matrix.mulVec (PEqualBQP.OCircuit.mat (PEqualBQP.dot s) C) (PEqualBQP.ket0 3) s) = 1 := by
  refine ⟨PEqualBQP.Outside.L_sep_1.bvCircuit, PEqualBQP.Outside.L_sep_1.bvCircuit_queries, ?_⟩
  intro s
  rw [PEqualBQP.Outside.L_sep_1.bvCircuit_out s]
  norm_num
