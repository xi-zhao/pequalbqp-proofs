import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sim_3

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

private lemma star_omega_mul_omega : star omega * omega = 1 := by
  have h1 : star omega = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    simp [omega, sub_eq_add_neg]
  rw [h1]
  unfold omega
  rw [div_mul_div_comm]
  have h2 : (1 - Complex.I) * (1 + Complex.I) = 2 := by
    ring_nf; simp [Complex.I_sq]; norm_num
  have h3 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    simpa only [pow_two] using sqrt2_sq
  rw [h2, h3]; norm_num

private lemma star_omega_mul_I : star omega * Complex.I = omega := by
  rw [← omega_sq, show star omega * omega ^ 2 = (star omega * omega) * omega by ring,
    star_omega_mul_omega, one_mul]

private lemma circuit_out_snoc {n : ℕ} (C : Circuit n) (g : Gate n) :
    Circuit.out (C ++ [g]) = g.mat.mulVec (Circuit.out C) := by
  unfold Circuit.out
  have hmat : Circuit.mat (C ++ [g]) = g.mat * Circuit.mat C := by
    simp only [Circuit.mat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hmat, ← Matrix.mulVec_mulVec]

private lemma out_nil {n : ℕ} : Circuit.out ([] : Circuit n) = ket0 n := by
  simp [Circuit.out, Circuit.mat]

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

private lemma mulVec_Sdg {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.Sdg q).mat.mulVec v x = (if x q = 0 then 1 else -Complex.I) * v x := by
  change ∑ z : Bits n, onQubit q matSdg x z * v z = _
  rw [Finset.sum_eq_single x]
  · simp only [onQubit, Matrix.of_apply, implies_true, ite_true]
    rcases fin2_cases (x q) with hq | hq <;> simp [hq, matSdg]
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
      · simp [matSdg, ha, hb]
      · simp [matSdg, ha, hb]
      · exact absurd (ha.trans hb.symm) hqne
    · rw [if_neg hall, zero_mul]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma mulVec_X {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.X q).mat.mulVec v x = v (Function.update x q (1 - x q)) := by
  change ∑ z : Bits n, onQubit q matX x z * v z = _
  rw [Finset.sum_eq_single (Function.update x q (1 - x q))]
  · simp only [onQubit, Matrix.of_apply]
    rw [if_pos (fun j hj => (Function.update_of_ne hj _ _).symm), Function.update_self]
    rcases fin2_cases (x q) with h | h <;> simp [h, matX]
  · intro z _ hzne
    simp only [onQubit, Matrix.of_apply]
    by_cases hall : ∀ j, j ≠ q → x j = z j
    · rw [if_pos hall]
      have hzq : z q ≠ 1 - x q := by
        intro h; apply hzne; funext j; by_cases hj : j = q
        · subst hj; simp [h]
        · rw [Function.update_of_ne hj]; exact (hall j hj).symm
      rcases fin2_cases (x q) with ha | ha <;> rcases fin2_cases (z q) with hb | hb
      · simp [matX, ha, hb]
      · exact absurd (by simp [ha, hb]) hzq
      · exact absurd (by simp [ha, hb]) hzq
      · simp [matX, ha, hb]
    · rw [if_neg hall, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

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

private def E0 : Circuit 6 :=
  [.H 0, .Sdg 0, .CNOT 0 1, .CNOT 0 2, .CNOT 0 3, .CNOT 0 4, .CNOT 0 5]
private def E1 : Circuit 6 :=
  [.H 0, .H 1, .H 2, .H 3, .H 4, .CNOT 0 5, .CNOT 1 5, .CNOT 2 5, .CNOT 3 5, .CNOT 4 5]
private def E2 : Circuit 6 :=
  E1 ++ [.S 0, .S 1, .S 2, .S 3, .S 4, .S 5]
private def O0 : Circuit 6 := E0 ++ [.X 0, .S 0]
private def O1 : Circuit 6 := E1 ++ [.X 0, .S 0]
private def O2 : Circuit 6 := E2 ++ [.X 0, .S 0]

private lemma E0_clifford : E0.IsClifford := by simp [Circuit.IsClifford, E0, Gate.isT]
private lemma E1_clifford : E1.IsClifford := by simp [Circuit.IsClifford, E1, Gate.isT]
private lemma E2_clifford : E2.IsClifford := by simp [Circuit.IsClifford, E2, E1, Gate.isT]
private lemma O0_clifford : O0.IsClifford := by simp [Circuit.IsClifford, O0, E0, Gate.isT]
private lemma O1_clifford : O1.IsClifford := by simp [Circuit.IsClifford, O1, E1, Gate.isT]
private lemma O2_clifford : O2.IsClifford := by simp [Circuit.IsClifford, O2, E2, E1, Gate.isT]

private lemma ket0_6 (y : Bits 6) :
    ket0 6 y = if y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0 then 1 else 0 := by
  unfold ket0
  have hiff : y = 0 ↔ y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0 := by
    constructor
    · intro h; subst h; simp
    · rintro ⟨a0, a1, a2, a3, a4, a5⟩; funext j; fin_cases j <;> simp [a0, a1, a2, a3, a4, a5]
  by_cases h : y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private lemma out_HSdg0 (x : Bits 6) :
    Circuit.out ([.H 0, .Sdg 0] : Circuit 6) x =
      (if x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0
       then (if x 0 = 0 then 1 else -Complex.I) else 0) / (Real.sqrt 2 : ℂ) := by
  have h : ([.H 0, .Sdg 0] : Circuit 6) = ([] ++ [.H 0]) ++ [.Sdg 0] := rfl
  rw [h, circuit_out_snoc, circuit_out_snoc, out_nil, mulVec_Sdg, mulVec_H, ket0_6, ket0_6]
  by_cases hr : x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0
  · rcases hr with ⟨h1, h2, h3, h4, h5⟩
    rcases fin2_cases (x 0) with h0 | h0 <;> (simp [h0, h1, h2, h3, h4, h5]; try ring)
  · simp [hr]

private lemma E0_out (x : Bits 6) :
    E0.out x =
      (if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 then 1
       else if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 1 ∧ x 4 = 1 ∧ x 5 = 1 then -Complex.I
       else 0) / (Real.sqrt 2 : ℂ) := by
  have h : E0 = ((((([.H 0, .Sdg 0] ++ [.CNOT 0 1]) ++ [.CNOT 0 2]) ++ [.CNOT 0 3]) ++ [.CNOT 0 4]) ++ [.CNOT 0 5]) := rfl
  rw [h, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc]
  rw [mulVec_CNOT (by decide), mulVec_CNOT (by decide), mulVec_CNOT (by decide),
    mulVec_CNOT (by decide), mulVec_CNOT (by decide), out_HSdg0]
  have hsub : ∀ a : Fin 2, 1 - a = 0 ↔ a = 1 := by intro a; fin_cases a <;> decide
  rcases fin2_cases (x 0) with h0 | h0
  · simp [h0]
  · have step : ∀ (y : Bits 6) (k : Fin 6), y 0 = 1 →
        (if y 0 = 0 then y else Function.update y k (1 - y k)) = Function.update y k (1 - y k) := by
      intro y k hy; rw [if_neg (by rw [hy]; decide)]
    have h0_5 : (Function.update x 5 (1 - x 5)) 0 = 1 := by rw [Function.update_of_ne (by decide), h0]
    have h0_4 : (Function.update (Function.update x 5 (1 - x 5)) 4 (1 - (Function.update x 5 (1 - x 5)) 4)) 0 = 1 := by
      rw [Function.update_of_ne (by decide), h0_5]
    have h0_3 : (Function.update (Function.update (Function.update x 5 (1 - x 5)) 4 (1 - (Function.update x 5 (1 - x 5)) 4)) 3
        (1 - (Function.update (Function.update x 5 (1 - x 5)) 4 (1 - (Function.update x 5 (1 - x 5)) 4)) 3)) 0 = 1 := by
      rw [Function.update_of_ne (by decide), h0_4]
    have h0_2 : (Function.update (Function.update (Function.update (Function.update x 5 (1 - x 5)) 4 (1 - (Function.update x 5 (1 - x 5)) 4)) 3
        (1 - (Function.update (Function.update x 5 (1 - x 5)) 4 (1 - (Function.update x 5 (1 - x 5)) 4)) 3)) 2
        (1 - (Function.update (Function.update (Function.update x 5 (1 - x 5)) 4 (1 - (Function.update x 5 (1 - x 5)) 4)) 3
        (1 - (Function.update (Function.update x 5 (1 - x 5)) 4 (1 - (Function.update x 5 (1 - x 5)) 4)) 3)) 2)) 0 = 1 := by
      rw [Function.update_of_ne (by decide), h0_3]
    rw [step x 5 h0, step _ 4 h0_5, step _ 3 h0_4, step _ 2 h0_3, step _ 1 h0_2]
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 6) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 6) ≠ 2),
      Function.update_of_ne (by decide : (0 : Fin 6) ≠ 3),
      Function.update_of_ne (by decide : (0 : Fin 6) ≠ 4),
      Function.update_of_ne (by decide : (0 : Fin 6) ≠ 5),
      Function.update_of_ne (by decide : (1 : Fin 6) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 6) ≠ 3),
      Function.update_of_ne (by decide : (1 : Fin 6) ≠ 4),
      Function.update_of_ne (by decide : (1 : Fin 6) ≠ 5),
      Function.update_of_ne (by decide : (2 : Fin 6) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 6) ≠ 3),
      Function.update_of_ne (by decide : (2 : Fin 6) ≠ 4),
      Function.update_of_ne (by decide : (2 : Fin 6) ≠ 5),
      Function.update_of_ne (by decide : (3 : Fin 6) ≠ 1),
      Function.update_of_ne (by decide : (3 : Fin 6) ≠ 2),
      Function.update_of_ne (by decide : (3 : Fin 6) ≠ 4),
      Function.update_of_ne (by decide : (3 : Fin 6) ≠ 5),
      Function.update_of_ne (by decide : (4 : Fin 6) ≠ 1),
      Function.update_of_ne (by decide : (4 : Fin 6) ≠ 2),
      Function.update_of_ne (by decide : (4 : Fin 6) ≠ 3),
      Function.update_of_ne (by decide : (4 : Fin 6) ≠ 5),
      Function.update_of_ne (by decide : (5 : Fin 6) ≠ 1),
      Function.update_of_ne (by decide : (5 : Fin 6) ≠ 2),
      Function.update_of_ne (by decide : (5 : Fin 6) ≠ 3),
      Function.update_of_ne (by decide : (5 : Fin 6) ≠ 4),
      h0, hsub, (by decide : (1 : Fin 2) ≠ 0), ite_false, ite_true, true_and, false_and]

private lemma out_H5 (x : Bits 6) :
    Circuit.out ([.H 0, .H 1, .H 2, .H 3, .H 4] : Circuit 6) x =
      (if x 5 = 0 then 1 else 0) / (Real.sqrt 2 : ℂ) ^ 5 := by
  have hsne : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt2_ne_zero
  have h1 : ∀ y : Bits 6, Circuit.out ([.H 0] : Circuit 6) y =
      (if y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0 then 1 else 0) / (Real.sqrt 2 : ℂ) := by
    intro y
    have : ([.H 0] : Circuit 6) = [] ++ [.H 0] := rfl
    rw [this, circuit_out_snoc, out_nil, mulVec_H, ket0_6, ket0_6]
    simp
  have h2 : ∀ y : Bits 6, Circuit.out ([.H 0, .H 1] : Circuit 6) y =
      (if y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0 then 1 else 0) / (Real.sqrt 2 : ℂ) ^ 2 := by
    intro y
    have : ([.H 0, .H 1] : Circuit 6) = [.H 0] ++ [.H 1] := rfl
    rw [this, circuit_out_snoc, mulVec_H, h1, h1]
    simp; split_ifs <;> ring
  have h3 : ∀ y : Bits 6, Circuit.out ([.H 0, .H 1, .H 2] : Circuit 6) y =
      (if y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0 then 1 else 0) / (Real.sqrt 2 : ℂ) ^ 3 := by
    intro y
    have : ([.H 0, .H 1, .H 2] : Circuit 6) = [.H 0, .H 1] ++ [.H 2] := rfl
    rw [this, circuit_out_snoc, mulVec_H, h2, h2]
    simp; split_ifs <;> ring
  have h4 : ∀ y : Bits 6, Circuit.out ([.H 0, .H 1, .H 2, .H 3] : Circuit 6) y =
      (if y 4 = 0 ∧ y 5 = 0 then 1 else 0) / (Real.sqrt 2 : ℂ) ^ 4 := by
    intro y
    have : ([.H 0, .H 1, .H 2, .H 3] : Circuit 6) = [.H 0, .H 1, .H 2] ++ [.H 3] := rfl
    rw [this, circuit_out_snoc, mulVec_H, h3, h3]
    simp; split_ifs <;> ring
  have h5 : ([.H 0, .H 1, .H 2, .H 3, .H 4] : Circuit 6) = [.H 0, .H 1, .H 2, .H 3] ++ [.H 4] := rfl
  rw [h5, circuit_out_snoc, mulVec_H, h4, h4]
  simp; split_ifs <;> ring

private lemma E1_out (x : Bits 6) :
    E1.out x = (if weight x % 2 = 0 then 1 else 0) / (Real.sqrt 2 : ℂ) ^ 5 := by
  have h : E1 = ((((([.H 0, .H 1, .H 2, .H 3, .H 4] ++ [.CNOT 0 5]) ++ [.CNOT 1 5]) ++ [.CNOT 2 5]) ++ [.CNOT 3 5]) ++ [.CNOT 4 5]) := rfl
  rw [h, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc]
  rw [mulVec_CNOT (by decide), mulVec_CNOT (by decide), mulVec_CNOT (by decide),
    mulVec_CNOT (by decide), mulVec_CNOT (by decide), out_H5]
  have hstep : ∀ (a b : Fin 2), (if a = 0 then b else 1 - b) = a + b := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hpar : ∀ (b0 b1 b2 b3 b4 b5 : Fin 2),
      ((b0 + b1 + b2 + b3 + b4 + b5 = (0 : Fin 2)) ↔
        ((b0 : ℕ) + (b1 : ℕ) + (b2 : ℕ) + (b3 : ℕ) + (b4 : ℕ) + (b5 : ℕ)) % 2 = 0) := by
    decide
  have hwt : weight x = (x 0 : ℕ) + (x 1 : ℕ) + (x 2 : ℕ) + (x 3 : ℕ) + (x 4 : ℕ) + (x 5 : ℕ) := by
    unfold weight
    rw [Fin.sum_univ_six]
  rw [hwt]
  congr 1
  have hupd : ∀ (y : Bits 6) (q : Fin 6), q ≠ 5 →
      (if y q = 0 then y else Function.update y 5 (1 - y 5)) =
        Function.update y 5 (y q + y 5) := by
    intro y q hq
    funext j
    by_cases hj : j = 5
    · subst hj; rw [Function.update_self]; split_ifs with hy
      · rw [hy, zero_add]
      · rw [Function.update_self]; exact (hstep (y q) (y 5)).symm ▸ by simp [hy]
    · rw [Function.update_of_ne hj]; split_ifs
      · rfl
      · exact Function.update_of_ne hj _ _
  rw [hupd x 4 (by decide),
    hupd _ 3 (by decide), hupd _ 2 (by decide), hupd _ 1 (by decide), hupd _ 0 (by decide)]
  simp only [Function.update_self,
    Function.update_of_ne (by decide : (3 : Fin 6) ≠ 5),
    Function.update_of_ne (by decide : (2 : Fin 6) ≠ 5),
    Function.update_of_ne (by decide : (1 : Fin 6) ≠ 5),
    Function.update_of_ne (by decide : (0 : Fin 6) ≠ 5)]
  have hsum : x 0 + (x 1 + (x 2 + (x 3 + (x 4 + x 5)))) = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := by abel
  rw [hsum]
  by_cases hp : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = 0
  · rw [if_pos hp, if_pos ((hpar (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)).mp hp)]
  · rw [if_neg hp, if_neg (fun h' => hp ((hpar (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)).mpr h'))]

private lemma E2_out (x : Bits 6) :
    E2.out x = Complex.I ^ weight x * E1.out x := by
  have h : E2 = (((((E1 ++ [.S 0]) ++ [.S 1]) ++ [.S 2]) ++ [.S 3]) ++ [.S 4]) ++ [.S 5] := rfl
  rw [h, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc,
    circuit_out_snoc, circuit_out_snoc, circuit_out_snoc]
  rw [mulVec_S, mulVec_S, mulVec_S, mulVec_S, mulVec_S, mulVec_S]
  have hI : ∀ a : Fin 2, (if a = 0 then (1 : ℂ) else Complex.I) = Complex.I ^ (a : ℕ) := by
    intro a; fin_cases a <;> simp
  simp only [hI]
  unfold weight
  rw [Fin.sum_univ_six, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

private lemma O_out (C : Circuit 6) (x : Bits 6) :
    (C ++ ([.X 0, .S 0] : Circuit 6)).out x =
      (if x 0 = 0 then 1 else Complex.I) * C.out (Function.update x 0 (1 - x 0)) := by
  have h : C ++ ([.X 0, .S 0] : Circuit 6) = (C ++ [.X 0]) ++ [.S 0] := by simp
  rw [h, circuit_out_snoc, circuit_out_snoc, mulVec_S, mulVec_X]

private noncomputable def c0 : ℂ := 1 / (2 * (Real.sqrt 2 : ℂ))
private noncomputable def c1 : ℂ := (-1 + Complex.I) / (2 * (Real.sqrt 2 : ℂ))
private noncomputable def c2 : ℂ := (-1 - Complex.I) / (2 * (Real.sqrt 2 : ℂ))

private lemma even_part_eq (x : Bits 6) :
    c0 * E0.out x + c1 * E1.out x + c2 * E2.out x =
      if weight x % 2 = 0 then magicT 6 x else 0 := by
  rw [E0_out, E2_out, E1_out]
  unfold c0 c1 c2 magicT
  have hwt_le : weight x ≤ 6 := by
    unfold weight; rw [Fin.sum_univ_six]
    have hle : ∀ i : Fin 6, (x i : ℕ) ≤ 1 := fun i => Nat.le_of_lt_succ (x i).isLt
    have := hle 0; have := hle 1; have := hle 2; have := hle 3; have := hle 4; have := hle 5
    omega
  have hzero_iff : (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0) ↔ weight x = 0 := by
    unfold weight; rw [Fin.sum_univ_six]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩; simp [h0, h1, h2, h3, h4, h5]
    · intro h
      have hle : ∀ i : Fin 6, (x i : ℕ) = 0 → x i = 0 := fun i hi => by ext; exact hi
      exact ⟨hle 0 (by omega), hle 1 (by omega), hle 2 (by omega),
             hle 3 (by omega), hle 4 (by omega), hle 5 (by omega)⟩
  have hone_iff : (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 1 ∧ x 4 = 1 ∧ x 5 = 1) ↔ weight x = 6 := by
    unfold weight; rw [Fin.sum_univ_six]
    have hle : ∀ i : Fin 6, (x i : ℕ) ≤ 1 := fun i => Nat.le_of_lt_succ (x i).isLt
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
    have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
    constructor
    · rintro ⟨a0, a1, a2, a3, a4, a5⟩; simp [a0, a1, a2, a3, a4, a5]
    · intro h
      have heq1 : ∀ i : Fin 6, (x i : ℕ) = 1 → x i = 1 := fun i hi => by ext; exact hi
      exact ⟨heq1 0 (by omega), heq1 1 (by omega), heq1 2 (by omega),
             heq1 3 (by omega), heq1 4 (by omega), heq1 5 (by omega)⟩
  have h0eq : (if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 then (1 : ℂ)
      else if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 1 ∧ x 4 = 1 ∧ x 5 = 1 then -Complex.I else 0) =
      (if weight x = 0 then 1 else if weight x = 6 then -Complex.I else 0) := by
    by_cases h0 : weight x = 0
    · rw [if_pos (hzero_iff.mpr h0), if_pos h0]
    · rw [if_neg (fun h => h0 (hzero_iff.mp h)), if_neg h0]
      by_cases h6 : weight x = 6
      · rw [if_pos (hone_iff.mpr h6), if_pos h6]
      · rw [if_neg (fun h => h6 (hone_iff.mp h)), if_neg h6]
  rw [h0eq]
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := sqrt2_sq
  have hs4 : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
    calc (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hs2]; norm_num
  have hs6 : (Real.sqrt 2 : ℂ) ^ 6 = 8 := by
    calc (Real.sqrt 2 : ℂ) ^ 6 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 3 := by ring
      _ = 8 := by rw [hs2]; norm_num
  have hsne : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt2_ne_zero
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  have hI6 : Complex.I ^ 6 = -1 := by
    calc Complex.I ^ 6 = Complex.I ^ 4 * Complex.I ^ 2 := by ring
      _ = -1 := by rw [hI4, Complex.I_sq]; norm_num
  have hom2 : omega ^ 2 = Complex.I := omega_sq
  have hom4 : omega ^ 4 = -1 := by
    calc omega ^ 4 = (omega ^ 2) ^ 2 := by ring
      _ = Complex.I ^ 2 := by rw [hom2]
      _ = -1 := Complex.I_sq
  have hom6 : omega ^ 6 = -Complex.I := by
    calc omega ^ 6 = omega ^ 4 * omega ^ 2 := by ring
      _ = (-1) * Complex.I := by rw [hom4, hom2]
      _ = -Complex.I := by ring
  have hcases : weight x = 0 ∨ weight x = 1 ∨ weight x = 2 ∨ weight x = 3 ∨
      weight x = 4 ∨ weight x = 5 ∨ weight x = 6 := by omega
  rcases hcases with hw | hw | hw | hw | hw | hw | hw
  all_goals
    rw [hw]
    try simp only [pow_zero, hom2, hom4, hom6]
    try norm_num
    try (field_simp [hsne]; ring_nf; simp only [Complex.I_sq, hI4, hI6, hs2, hs4, hs6]; ring)
    try ring

private lemma weight_flip0 (x : Bits 6) :
    (x 0 = 0 → weight (Function.update x 0 (1 - x 0)) = weight x + 1) ∧
    (x 0 = 1 → weight x = weight (Function.update x 0 (1 - x 0)) + 1) := by
  unfold weight
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [Function.update_self, Function.update_of_ne,
    (by decide : (1 : Fin 6) ≠ 0), (by decide : (2 : Fin 6) ≠ 0),
    (by decide : (3 : Fin 6) ≠ 0), (by decide : (4 : Fin 6) ≠ 0),
    (by decide : (5 : Fin 6) ≠ 0)]
  constructor
  · intro h0; simp [h0]; omega
  · intro h1; simp [h1]; omega

private lemma odd_part_eq (x : Bits 6) :
    (star omega * c0) * O0.out x + (star omega * c1) * O1.out x + (star omega * c2) * O2.out x =
      if weight x % 2 = 1 then magicT 6 x else 0 := by
  unfold O0 O1 O2
  rw [O_out, O_out, O_out]
  set x' := Function.update x 0 (1 - x 0)
  have hfac :
      (star omega * c0) * ((if x 0 = 0 then 1 else Complex.I) * E0.out x') +
      (star omega * c1) * ((if x 0 = 0 then 1 else Complex.I) * E1.out x') +
      (star omega * c2) * ((if x 0 = 0 then 1 else Complex.I) * E2.out x') =
      star omega * (if x 0 = 0 then 1 else Complex.I) *
        (c0 * E0.out x' + c1 * E1.out x' + c2 * E2.out x') := by ring
  rw [hfac, even_part_eq x']
  rcases fin2_cases (x 0) with h0 | h1
  · have hw : weight x' = weight x + 1 := (weight_flip0 x).1 h0
    rw [if_pos h0, mul_one, hw]
    by_cases hp : weight x % 2 = 1
    · have hp' : (weight x + 1) % 2 = 0 := by omega
      rw [if_pos hp', if_pos hp]
      unfold magicT
      rw [hw, pow_succ]
      have hmul : star omega * (omega ^ weight x * omega / (Real.sqrt 2 : ℂ) ^ 6) =
          (star omega * omega) * (omega ^ weight x / (Real.sqrt 2 : ℂ) ^ 6) := by ring
      rw [hmul, star_omega_mul_omega, one_mul]
    · have hp' : (weight x + 1) % 2 ≠ 0 := by omega
      rw [if_neg hp', if_neg hp, mul_zero]
  · have hw : weight x = weight x' + 1 := (weight_flip0 x).2 h1
    rw [if_neg (by rw [h1]; decide)]
    by_cases hp : weight x % 2 = 1
    · have hp' : weight x' % 2 = 0 := by omega
      rw [if_pos hp', if_pos hp]
      unfold magicT
      rw [hw, pow_succ omega]
      have hmul : star omega * Complex.I * (omega ^ weight x' / (Real.sqrt 2 : ℂ) ^ 6) =
          (star omega * Complex.I) * omega ^ weight x' / (Real.sqrt 2 : ℂ) ^ 6 := by ring
      rw [hmul, star_omega_mul_I]
      ring
    · have hp' : weight x' % 2 ≠ 0 := by omega
      rw [if_neg hp', if_neg hp, mul_zero]

end PEqualBQP.Outside.L_sim_3

theorem PEqualBQP.Outside.L_sim_3 :
    PEqualBQP.StabRankLE (PEqualBQP.magicT 6) 7 := by
  refine ⟨![PEqualBQP.Outside.L_sim_3.c0,
            PEqualBQP.Outside.L_sim_3.c1,
            PEqualBQP.Outside.L_sim_3.c2,
            star PEqualBQP.omega * PEqualBQP.Outside.L_sim_3.c0,
            star PEqualBQP.omega * PEqualBQP.Outside.L_sim_3.c1,
            star PEqualBQP.omega * PEqualBQP.Outside.L_sim_3.c2,
            0],
          ![PEqualBQP.Outside.L_sim_3.E0.out,
            PEqualBQP.Outside.L_sim_3.E1.out,
            PEqualBQP.Outside.L_sim_3.E2.out,
            PEqualBQP.Outside.L_sim_3.O0.out,
            PEqualBQP.Outside.L_sim_3.O1.out,
            PEqualBQP.Outside.L_sim_3.O2.out,
            PEqualBQP.Outside.L_sim_3.E0.out], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨PEqualBQP.Outside.L_sim_3.E0, PEqualBQP.Outside.L_sim_3.E0_clifford, rfl⟩
    · exact ⟨PEqualBQP.Outside.L_sim_3.E1, PEqualBQP.Outside.L_sim_3.E1_clifford, rfl⟩
    · exact ⟨PEqualBQP.Outside.L_sim_3.E2, PEqualBQP.Outside.L_sim_3.E2_clifford, rfl⟩
    · exact ⟨PEqualBQP.Outside.L_sim_3.O0, PEqualBQP.Outside.L_sim_3.O0_clifford, rfl⟩
    · exact ⟨PEqualBQP.Outside.L_sim_3.O1, PEqualBQP.Outside.L_sim_3.O1_clifford, rfl⟩
    · exact ⟨PEqualBQP.Outside.L_sim_3.O2, PEqualBQP.Outside.L_sim_3.O2_clifford, rfl⟩
    · exact ⟨PEqualBQP.Outside.L_sim_3.E0, PEqualBQP.Outside.L_sim_3.E0_clifford, rfl⟩
  · funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_seven]
    change PEqualBQP.magicT 6 x =
      PEqualBQP.Outside.L_sim_3.c0 * PEqualBQP.Outside.L_sim_3.E0.out x +
      PEqualBQP.Outside.L_sim_3.c1 * PEqualBQP.Outside.L_sim_3.E1.out x +
      PEqualBQP.Outside.L_sim_3.c2 * PEqualBQP.Outside.L_sim_3.E2.out x +
      (star PEqualBQP.omega * PEqualBQP.Outside.L_sim_3.c0) * PEqualBQP.Outside.L_sim_3.O0.out x +
      (star PEqualBQP.omega * PEqualBQP.Outside.L_sim_3.c1) * PEqualBQP.Outside.L_sim_3.O1.out x +
      (star PEqualBQP.omega * PEqualBQP.Outside.L_sim_3.c2) * PEqualBQP.Outside.L_sim_3.O2.out x +
      0 * PEqualBQP.Outside.L_sim_3.E0.out x
    have hgrp :
        PEqualBQP.Outside.L_sim_3.c0 * PEqualBQP.Outside.L_sim_3.E0.out x +
        PEqualBQP.Outside.L_sim_3.c1 * PEqualBQP.Outside.L_sim_3.E1.out x +
        PEqualBQP.Outside.L_sim_3.c2 * PEqualBQP.Outside.L_sim_3.E2.out x +
        (star PEqualBQP.omega * PEqualBQP.Outside.L_sim_3.c0) * PEqualBQP.Outside.L_sim_3.O0.out x +
        (star PEqualBQP.omega * PEqualBQP.Outside.L_sim_3.c1) * PEqualBQP.Outside.L_sim_3.O1.out x +
        (star PEqualBQP.omega * PEqualBQP.Outside.L_sim_3.c2) * PEqualBQP.Outside.L_sim_3.O2.out x +
        0 * PEqualBQP.Outside.L_sim_3.E0.out x =
        (PEqualBQP.Outside.L_sim_3.c0 * PEqualBQP.Outside.L_sim_3.E0.out x +
         PEqualBQP.Outside.L_sim_3.c1 * PEqualBQP.Outside.L_sim_3.E1.out x +
         PEqualBQP.Outside.L_sim_3.c2 * PEqualBQP.Outside.L_sim_3.E2.out x) +
        ((star PEqualBQP.omega * PEqualBQP.Outside.L_sim_3.c0) * PEqualBQP.Outside.L_sim_3.O0.out x +
         (star PEqualBQP.omega * PEqualBQP.Outside.L_sim_3.c1) * PEqualBQP.Outside.L_sim_3.O1.out x +
         (star PEqualBQP.omega * PEqualBQP.Outside.L_sim_3.c2) * PEqualBQP.Outside.L_sim_3.O2.out x) := by
      ring
    rw [hgrp, PEqualBQP.Outside.L_sim_3.even_part_eq, PEqualBQP.Outside.L_sim_3.odd_part_eq]
    by_cases hp : PEqualBQP.weight x % 2 = 0
    · have hp1 : PEqualBQP.weight x % 2 ≠ 1 := by omega
      simp [hp, hp1]
    · have hp1 : PEqualBQP.weight x % 2 = 1 := by omega
      simp [hp, hp1]
