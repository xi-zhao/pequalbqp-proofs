import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sim_2

open PEqualBQP

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma sqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h; have hs := sqrt2_sq; rw [h] at hs; norm_num at hs

private lemma omega_sq : omega ^ 2 = Complex.I := by
  unfold omega
  rw [div_pow, sqrt2_sq]
  have h1 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    ring_nf
    simp [Complex.I_sq]
  rw [h1]
  ring

private lemma foldl_mul_right {n : ℕ} (C : Circuit n) (M : Op n) :
    C.foldl (fun U g => g.mat * U) M = Circuit.mat C * M := by
  induction C generalizing M with
  | nil => simp [Circuit.mat]
  | cons g C ih =>
    simp only [Circuit.mat, List.foldl_cons, mul_one]
    rw [ih (g.mat * M), ih g.mat, Matrix.mul_assoc]

private lemma circuit_out_snoc {n : ℕ} (C : Circuit n) (g : Gate n) :
    Circuit.out (C ++ [g]) = g.mat.mulVec (Circuit.out C) := by
  unfold Circuit.out
  have hmat : Circuit.mat (C ++ [g]) = g.mat * Circuit.mat C := by
    simp only [Circuit.mat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hmat, ← Matrix.mulVec_mulVec]

private lemma sum_bits_eq_update {n : ℕ} (q : Fin n) (x : Bits n)
    (f : Bits n → ℂ)
    (hf : ∀ z, (¬ ∀ j, j ≠ q → z j = x j) → f z = 0) :
    ∑ z : Bits n, f z =
      f (Function.update x q 0) + f (Function.update x q 1) := by
  have hne : Function.update x q 0 ≠ Function.update x q 1 := by
    intro h; have hq := congrFun h q; simp at hq
  rw [← Finset.sum_subset (Finset.subset_univ
    ({Function.update x q 0, Function.update x q 1} : Finset (Bits n)))]
  · rw [Finset.sum_pair hne]
  · intro z _ hz
    apply hf; intro hall; apply hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases fin2_cases (z q) with h | h
    · left; funext j; by_cases hj : j = q
      · subst hj; simpa using h
      · rw [Function.update_of_ne hj]; exact hall j hj
    · right; funext j; by_cases hj : j = q
      · subst hj; simpa using h
      · rw [Function.update_of_ne hj]; exact hall j hj

private lemma mulVec_H {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.H q).mat.mulVec v x =
      (v (Function.update x q 0) +
        (if x q = 0 then 1 else -1) * v (Function.update x q 1)) / (Real.sqrt 2 : ℂ) := by
  change ∑ z : Bits n, onQubit q matH x z * v z = _
  rw [sum_bits_eq_update q x]
  · have h0 : ∀ j, j ≠ q → x j = Function.update x q 0 j :=
      fun j hj => (Function.update_of_ne hj _ _).symm
    have h1 : ∀ j, j ≠ q → x j = Function.update x q 1 j :=
      fun j hj => (Function.update_of_ne hj _ _).symm
    simp only [onQubit, Matrix.of_apply, Function.update_self]
    rw [if_pos h0, if_pos h1]
    rcases fin2_cases (x q) with hq | hq <;> simp [hq, matH] <;> ring
  · intro z hz
    have hxz : ¬ ∀ j, j ≠ q → x j = z j := fun h => hz fun j hj => (h j hj).symm
    simp only [onQubit, Matrix.of_apply]
    rw [if_neg hxz, zero_mul]

private lemma mulVec_S {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.S q).mat.mulVec v x = (if x q = 0 then 1 else Complex.I) * v x := by
  change ∑ z : Bits n, onQubit q matS x z * v z = _
  rw [Finset.sum_eq_single x]
  · simp only [onQubit, Matrix.of_apply, implies_true, ite_true]
    rcases fin2_cases (x q) with hq | hq <;> simp [hq, matS]
  · intro z _ hzx
    simp only [onQubit, Matrix.of_apply]
    by_cases hall : ∀ j, j ≠ q → x j = z j
    · rw [if_pos hall]
      have hqne : x q ≠ z q := by
        intro hq; apply hzx; funext j; by_cases hj : j = q
        · subst hj; exact hq.symm
        · exact (hall j hj).symm
      rcases fin2_cases (x q) with ha | ha <;> rcases fin2_cases (z q) with hb | hb
      · exact absurd (ha.trans hb.symm) hqne
      · simp [matS, ha, hb]
      · simp [matS, ha, hb]
      · exact absurd (ha.trans hb.symm) hqne
    · rw [if_neg hall, zero_mul]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma mulVec_CNOT {n : ℕ} {c t : Fin n} (hct : c ≠ t) (v : Amp n) (x : Bits n) :
    (Gate.CNOT c t).mat.mulVec v x =
      v (if x c = 0 then x else Function.update x t (1 - x t)) := by
  change ∑ z : Bits n, controlled c t matX x z * v z = _
  by_cases hxc : x c = 0
  · rw [if_pos hxc, Finset.sum_eq_single x]
    · simp [controlled, hct, hxc]
    · intro z _ hzx; simp [controlled, hct, hxc, Ne.symm hzx]
    · intro h; exact absurd (Finset.mem_univ x) h
  · rw [if_neg hxc, Finset.sum_eq_single (Function.update x t (1 - x t))]
    · simp only [controlled, Matrix.of_apply, hct, ite_false, hxc]
      rw [if_pos (fun j hj => (Function.update_of_ne hj _ _).symm), Function.update_self]
      rcases fin2_cases (x t) with h | h <;> simp [h, matX]
    · intro z _ hzne
      simp only [controlled, Matrix.of_apply, hct, ite_false, hxc]
      by_cases hall : ∀ j, j ≠ t → x j = z j
      · rw [if_pos hall]
        have hzt : z t ≠ 1 - x t := by
          intro h; apply hzne; funext j; by_cases hj : j = t
          · subst hj; simp [h]
          · rw [Function.update_of_ne hj]; exact (hall j hj).symm
        rcases fin2_cases (x t) with ha | ha <;> rcases fin2_cases (z t) with hb | hb
        · simp [matX, ha, hb]
        · exact absurd (by simp [ha, hb]) hzt
        · exact absurd (by simp [ha, hb]) hzt
        · simp [matX, ha, hb]
      · rw [if_neg hall, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma mulVec_CZ {n : ℕ} {c t : Fin n} (hct : c ≠ t) (v : Amp n) (x : Bits n) :
    (Gate.CZ c t).mat.mulVec v x =
      (if x c = 1 ∧ x t = 1 then (-1 : ℂ) else 1) * v x := by
  change ∑ z : Bits n, controlled c t matZ x z * v z = _
  rw [Finset.sum_eq_single x]
  · simp only [controlled, Matrix.of_apply, hct, ite_false]
    rcases fin2_cases (x c) with hc | hc <;> rcases fin2_cases (x t) with ht | ht
    · simp [hc, ht]
    · simp [hc, ht]
    · simp [hc, ht, matZ]
    · simp [hc, ht, matZ]
  · intro z _ hzx
    simp only [controlled, Matrix.of_apply, hct, ite_false]
    by_cases hxc : x c = 0
    · simp [hxc, Ne.symm hzx]
    · rw [if_neg hxc]
      by_cases hall : ∀ j, j ≠ t → x j = z j
      · rw [if_pos hall]
        have htne : x t ≠ z t := by
          intro h; apply hzx; funext j; by_cases hj : j = t
          · subst hj; exact h.symm
          · exact (hall j hj).symm
        rcases fin2_cases (x t) with ha | ha <;> rcases fin2_cases (z t) with hb | hb
        · exact absurd (ha.trans hb.symm) htne
        · simp [matZ, ha, hb]
        · simp [matZ, ha, hb]
        · exact absurd (ha.trans hb.symm) htne
      · rw [if_neg hall, zero_mul]
  · intro h; exact absurd (Finset.mem_univ x) h

private def C0 : Circuit 3 := [.H 0, .CNOT 0 1, .CNOT 0 2]
private def C1 : Circuit 3 := [.H 0, .H 1, .H 2, .S 0, .S 1, .S 2]
private def C2 : Circuit 3 := [.H 0, .H 1, .H 2, .CZ 0 1, .CZ 0 2, .CZ 1 2, .S 0, .S 1, .S 2]

private lemma C0_clifford : C0.IsClifford := by simp [Circuit.IsClifford, C0, Gate.isT]
private lemma C1_clifford : C1.IsClifford := by simp [Circuit.IsClifford, C1, Gate.isT]
private lemma C2_clifford : C2.IsClifford := by simp [Circuit.IsClifford, C2, Gate.isT]

private lemma ket0_3 (y : Bits 3) :
    ket0 3 y = if y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 then 1 else 0 := by
  unfold ket0
  have hiff : y = 0 ↔ y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 := by
    constructor
    · intro h; subst h; simp
    · rintro ⟨a0, a1, a2⟩; funext j; fin_cases j <;> simp [a0, a1, a2]
  by_cases h : y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private lemma out_nil {n : ℕ} : Circuit.out ([] : Circuit n) = ket0 n := by
  simp [Circuit.out, Circuit.mat]

private lemma C0_out (x : Bits 3) :
    C0.out x = (if (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) ∨ (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1) then 1 else 0) /
      (Real.sqrt 2 : ℂ) := by
  have h : C0 = (([] ++ [.H 0]) ++ [.CNOT 0 1]) ++ [.CNOT 0 2] := rfl
  rw [h, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc, out_nil]
  rw [mulVec_CNOT (by decide), mulVec_CNOT (by decide), mulVec_H, ket0_3, ket0_3]
  rcases fin2_cases (x 0) with h0 | h0 <;>
    rcases fin2_cases (x 1) with h1 | h1 <;>
    rcases fin2_cases (x 2) with h2 | h2 <;>
    simp [h0, h1, h2]

private lemma out_HHH (x : Bits 3) :
    Circuit.out ([.H 0, .H 1, .H 2] : Circuit 3) x = 1 / (Real.sqrt 2 : ℂ) ^ 3 := by
  have h1 : ∀ y : Bits 3, Circuit.out ([.H 0] : Circuit 3) y =
      (if y 1 = 0 ∧ y 2 = 0 then 1 else 0) / (Real.sqrt 2 : ℂ) := by
    intro y
    have : ([.H 0] : Circuit 3) = [] ++ [.H 0] := rfl
    rw [this, circuit_out_snoc, out_nil, mulVec_H, ket0_3, ket0_3]
    simp
  have h2 : ∀ y : Bits 3, Circuit.out ([.H 0, .H 1] : Circuit 3) y =
      (if y 2 = 0 then 1 else 0) / (Real.sqrt 2 : ℂ) ^ 2 := by
    intro y
    have : ([.H 0, .H 1] : Circuit 3) = [.H 0] ++ [.H 1] := rfl
    rw [this, circuit_out_snoc, mulVec_H, h1, h1]
    simp; split_ifs <;> ring
  have h3 : ([.H 0, .H 1, .H 2] : Circuit 3) = [.H 0, .H 1] ++ [.H 2] := rfl
  rw [h3, circuit_out_snoc, mulVec_H, h2, h2]
  simp; ring

private lemma C1_out (x : Bits 3) :
    C1.out x =
      (if x 2 = 0 then 1 else Complex.I) *
      ((if x 1 = 0 then 1 else Complex.I) *
       ((if x 0 = 0 then 1 else Complex.I) * (1 / (Real.sqrt 2 : ℂ) ^ 3))) := by
  have h : C1 = ((([.H 0, .H 1, .H 2] ++ [.S 0]) ++ [.S 1]) ++ [.S 2]) := rfl
  rw [h, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc]
  rw [mulVec_S, mulVec_S, mulVec_S, out_HHH]

private lemma C2_out (x : Bits 3) :
    C2.out x =
      (if x 2 = 0 then 1 else Complex.I) *
      ((if x 1 = 0 then 1 else Complex.I) *
       ((if x 0 = 0 then 1 else Complex.I) *
        ((if x 1 = 1 ∧ x 2 = 1 then (-1 : ℂ) else 1) *
         ((if x 0 = 1 ∧ x 2 = 1 then (-1 : ℂ) else 1) *
          ((if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) * (1 / (Real.sqrt 2 : ℂ) ^ 3)))))) := by
  have h : C2 = (((((([.H 0, .H 1, .H 2] ++ [.CZ 0 1]) ++ [.CZ 0 2]) ++ [.CZ 1 2]) ++ [.S 0]) ++ [.S 1]) ++ [.S 2]) := rfl
  rw [h, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc,
    circuit_out_snoc, circuit_out_snoc, circuit_out_snoc]
  rw [mulVec_S, mulVec_S, mulVec_S, mulVec_CZ (by decide), mulVec_CZ (by decide), mulVec_CZ (by decide), out_HHH]

end PEqualBQP.Outside.L_sim_2

theorem PEqualBQP.Outside.L_sim_2 :
    PEqualBQP.StabRankLE (PEqualBQP.magicT 3) 3 := by
  refine ⟨![((1 + Complex.I * PEqualBQP.omega) / 2),
            ((-Complex.I - Complex.I * PEqualBQP.omega) / 2),
            ((Complex.I - Complex.I * PEqualBQP.omega) / 2)],
          ![PEqualBQP.Outside.L_sim_2.C0.out,
            PEqualBQP.Outside.L_sim_2.C1.out,
            PEqualBQP.Outside.L_sim_2.C2.out], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨PEqualBQP.Outside.L_sim_2.C0, PEqualBQP.Outside.L_sim_2.C0_clifford, rfl⟩
    · exact ⟨PEqualBQP.Outside.L_sim_2.C1, PEqualBQP.Outside.L_sim_2.C1_clifford, rfl⟩
    · exact ⟨PEqualBQP.Outside.L_sim_2.C2, PEqualBQP.Outside.L_sim_2.C2_clifford, rfl⟩
  · funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [PEqualBQP.Outside.L_sim_2.C0_out, PEqualBQP.Outside.L_sim_2.C1_out,
      PEqualBQP.Outside.L_sim_2.C2_out]
    unfold PEqualBQP.magicT PEqualBQP.weight
    rw [Fin.sum_univ_three]
    have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := PEqualBQP.Outside.L_sim_2.sqrt2_sq
    have hsne : (Real.sqrt 2 : ℂ) ≠ 0 := PEqualBQP.Outside.L_sim_2.sqrt2_ne_zero
    have hom2 : PEqualBQP.omega ^ 2 = Complex.I := PEqualBQP.Outside.L_sim_2.omega_sq
    have hom3 : PEqualBQP.omega ^ 3 = Complex.I * PEqualBQP.omega := by
      calc PEqualBQP.omega ^ 3 = PEqualBQP.omega ^ 2 * PEqualBQP.omega := by ring
        _ = Complex.I * PEqualBQP.omega := by rw [hom2]
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num
    rcases PEqualBQP.Outside.L_sim_2.fin2_cases (x 0) with h0 | h0 <;>
      rcases PEqualBQP.Outside.L_sim_2.fin2_cases (x 1) with h1 | h1 <;>
      rcases PEqualBQP.Outside.L_sim_2.fin2_cases (x 2) with h2 | h2
    all_goals
      simp only [h0, h1, h2, Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.add_zero,
        ite_true, ite_false, and_self, and_true, true_and, and_false, false_and,
        or_true, true_or, or_false, false_or, zero_div, mul_zero, zero_mul, add_zero, zero_add,
        one_mul, mul_one, pow_zero, pow_one, hom2, hom3]
      try norm_num
      try (field_simp [hsne]; ring_nf; simp only [Complex.I_sq, hI4, hs2]; ring)
      try ring
