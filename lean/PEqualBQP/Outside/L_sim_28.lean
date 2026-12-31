import Mathlib.Tactic
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sim_28

open PEqualBQP

private noncomputable def run {n : ℕ} (C : Circuit n) (v : Amp n) : Amp n :=
  C.foldl (fun w g => g.mat.mulVec w) v

private theorem run_append {n : ℕ} (C D : Circuit n) (v : Amp n) :
    run (C ++ D) v = run D (run C v) := List.foldl_append

private theorem output {n : ℕ} (C : Circuit n) : C.out = run C (ket0 n) := by
  have fold (U : Op n) :
      (C.foldl (fun A g => g.mat * A) U).mulVec (ket0 n) = run C (U.mulVec (ket0 n)) := by
    induction C generalizing U with
    | nil => rfl
    | cons g C ih =>
      rw [List.foldl_cons, ih, ← Matrix.mulVec_mulVec]
      rfl
  simpa only [Circuit.out, Circuit.mat, Matrix.one_mulVec] using fold 1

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
private lemma mulVec_Z {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.Z q).mat.mulVec v x = (if x q = 0 then 1 else -1) * v x := by
  change ∑ z : Bits n, onQubit q matZ x z * v z = _
  rw [Finset.sum_eq_single x]
  · simp only [onQubit, Matrix.of_apply, implies_true, ite_true]
    rcases fin2_cases (x q) with hq | hq <;> simp [hq, matZ]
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
      · simp [matZ, ha, hb]
      · simp [matZ, ha, hb]
      · exact absurd (ha.trans hb.symm) hqne
    · rw [if_neg hall, zero_mul]
  · intro h; exact absurd (Finset.mem_univ x) h


structure ZW where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

structure SV where
  e00 : ZW
  e01 : ZW
  e10 : ZW
  e11 : ZW
deriving DecidableEq

def ZW.add (x y : ZW) : ZW := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def ZW.neg (x : ZW) : ZW := ⟨-x.a, -x.b, -x.c, -x.d⟩
def ZW.sub (x y : ZW) : ZW := x.add y.neg
def ZW.mw (x : ZW) : ZW := ⟨-x.d, x.a, x.b, x.c⟩
def ZW.mwk : ℕ → ZW → ZW
  | 0, x => x
  | k + 1, x => ZW.mw (ZW.mwk k x)
def ZW.sq2 (x : ZW) : ZW := (ZW.mw x).sub (ZW.mw (ZW.mw (ZW.mw x)))
def ZW.two (x : ZW) : ZW := ⟨2 * x.a, 2 * x.b, 2 * x.c, 2 * x.d⟩
def ZW.conj (x : ZW) : ZW := ⟨x.a, -x.d, -x.c, -x.b⟩
def ZW.zero : ZW := ⟨0, 0, 0, 0⟩

def SV.map (f : ZW → ZW) (s : SV) : SV := ⟨f s.e00, f s.e01, f s.e10, f s.e11⟩
def SV.get (s : SV) (i j : Fin 2) : ZW :=
  if i = 0 then (if j = 0 then s.e00 else s.e01) else (if j = 0 then s.e10 else s.e11)
def SV.zero : SV := ⟨ZW.zero, ZW.zero, ZW.zero, ZW.zero⟩

def gH0 (s : SV) : SV := ⟨s.e00.add s.e10, s.e01.add s.e11, s.e00.sub s.e10, s.e01.sub s.e11⟩
def gH1 (s : SV) : SV := ⟨s.e00.add s.e01, s.e00.sub s.e01, s.e10.add s.e11, s.e10.sub s.e11⟩
def gS0 (s : SV) : SV := ⟨s.e00, s.e01, ZW.mwk 2 s.e10, ZW.mwk 2 s.e11⟩
def gS1 (s : SV) : SV := ⟨s.e00, ZW.mwk 2 s.e01, s.e10, ZW.mwk 2 s.e11⟩
def gSdg0 (s : SV) : SV := ⟨s.e00, s.e01, ZW.mwk 6 s.e10, ZW.mwk 6 s.e11⟩
def gSdg1 (s : SV) : SV := ⟨s.e00, ZW.mwk 6 s.e01, s.e10, ZW.mwk 6 s.e11⟩
def gX0 (s : SV) : SV := ⟨s.e10, s.e11, s.e00, s.e01⟩
def gX1 (s : SV) : SV := ⟨s.e01, s.e00, s.e11, s.e10⟩
def gZ0 (s : SV) : SV := ⟨s.e00, s.e01, s.e10.neg, s.e11.neg⟩
def gZ1 (s : SV) : SV := ⟨s.e00, s.e01.neg, s.e10, s.e11.neg⟩
def gCX01 (s : SV) : SV := ⟨s.e00, s.e01, s.e11, s.e10⟩
def gCX10 (s : SV) : SV := ⟨s.e00, s.e11, s.e10, s.e01⟩
def gCZ (s : SV) : SV := ⟨s.e00, s.e01, s.e10, s.e11.neg⟩

def zinner (s : SV) : ZW :=
  ((s.e00.conj).add (ZW.mw s.e01.conj)).add ((ZW.mw s.e10.conj).add (ZW.mwk 2 s.e11.conj))

def ZW.P (z : ZW) : ℤ := z.a * z.a + z.b * z.b + z.c * z.c + z.d * z.d
def ZW.Q (z : ZW) : ℤ := z.a * z.b + z.b * z.c + z.c * z.d - z.a * z.d

def goodAB (A B : ℤ) : Prop :=
  (0 ≤ A ∧ 0 ≤ B) ∨ (0 ≤ A ∧ B < 0 ∧ 2 * B * B ≤ A * A) ∨ (A < 0 ∧ 0 ≤ B ∧ A * A ≤ 2 * B * B)

instance (A B : ℤ) : Decidable (goodAB A B) := by unfold goodAB; infer_instance


noncomputable def ι (x : ZW) : ℂ :=
  (x.a : ℂ) + (x.b : ℂ) * omega + (x.c : ℂ) * omega ^ 2 + (x.d : ℂ) * omega ^ 3

lemma omega_four : omega ^ 4 = -1 := by
  rw [show omega ^ 4 = (omega ^ 2) ^ 2 by ring, omega_sq, Complex.I_sq]

lemma omega_cube : omega ^ 3 = omega * Complex.I := by
  rw [show omega ^ 3 = omega * omega ^ 2 by ring, omega_sq]

lemma ι_add (x y : ZW) : ι (x.add y) = ι x + ι y := by
  simp only [ι, ZW.add]; push_cast; ring

lemma ι_neg (x : ZW) : ι x.neg = - ι x := by
  simp only [ι, ZW.neg]; push_cast; ring

lemma ι_sub (x y : ZW) : ι (x.sub y) = ι x - ι y := by
  rw [ZW.sub, ι_add, ι_neg]; ring

lemma ι_mw (x : ZW) : ι x.mw = omega * ι x := by
  simp only [ι, ZW.mw]; push_cast
  linear_combination (-(x.d : ℂ)) * omega_four

lemma ι_mwk (k : ℕ) (x : ZW) : ι (ZW.mwk k x) = omega ^ k * ι x := by
  induction k with
  | zero => simp [ZW.mwk]
  | succ k ih => rw [ZW.mwk, ι_mw, ih, pow_succ]; ring

lemma omega_sub : omega - omega ^ 3 = (Real.sqrt 2 : ℂ) := by
  rw [omega_cube, show omega - omega * Complex.I = (1 + Complex.I) * (1 - Complex.I) / (Real.sqrt 2 : ℂ) by
    unfold omega; ring]
  rw [show (1 + Complex.I) * (1 - Complex.I) = 2 by ring_nf; rw [Complex.I_sq]; ring]
  rw [div_eq_iff sqrt2_ne_zero, ← pow_two, sqrt2_sq]

lemma ι_sq2 (x : ZW) : ι x.sq2 = (Real.sqrt 2 : ℂ) * ι x := by
  unfold ZW.sq2; rw [ι_sub, ι_mw, ι_mw, ι_mw, ι_mw, ← omega_sub]; ring

lemma ι_two (x : ZW) : ι x.two = 2 * ι x := by
  simp only [ι, ZW.two]; push_cast; ring

lemma star_omega : star omega = -omega ^ 3 := by
  rw [omega_cube]
  unfold omega
  rw [star_div₀]
  simp only [star_add, star_one, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring_nf; rw [Complex.I_sq]; ring

lemma ι_conj (x : ZW) : star (ι x) = ι x.conj := by
  simp only [ι, ZW.conj, star_add, star_mul', star_pow, star_omega, star_intCast]
  push_cast
  linear_combination ((x.c : ℂ) * omega ^ 2 - (x.d : ℂ) * omega * (omega ^ 4 - 1)) * omega_four

lemma omega_eq : omega = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
  unfold omega
  rw [div_eq_iff sqrt2_ne_zero]
  push_cast
  linear_combination (-(1 + Complex.I) / 2) * sqrt2_sq

lemma ι_alt (x : ZW) : ι x = ((x.a + (x.b - x.d) * (Real.sqrt 2 / 2) : ℝ) : ℂ) +
    ((x.c + (x.b + x.d) * (Real.sqrt 2 / 2) : ℝ) : ℂ) * Complex.I := by
  rw [ι, omega_cube, omega_sq, omega_eq]
  push_cast
  ring_nf; rw [Complex.I_sq]; ring

lemma normSq_ι (x : ZW) : Complex.normSq (ι x) = (x.P : ℝ) + Real.sqrt 2 * (x.Q : ℝ) := by
  rw [ι_alt, Complex.normSq_add_mul_I]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [ZW.P, ZW.Q]; push_cast
  linear_combination (((x.b : ℝ) - x.d) ^ 2 / 4 + ((x.b : ℝ) + x.d) ^ 2 / 4) * hs

lemma good_le (A B : ℤ) (h : goodAB A B) : 0 ≤ (A : ℝ) + Real.sqrt 2 * B := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rcases h with ⟨hA, hB⟩ | ⟨hA, hB, hAB⟩ | ⟨hA, hB, hAB⟩
  · have : (0:ℝ) ≤ A := by exact_mod_cast hA
    have : (0:ℝ) ≤ B := by exact_mod_cast hB
    positivity
  · have hA' : (0:ℝ) ≤ A := by exact_mod_cast hA
    have hB' : (B:ℝ) < 0 := by exact_mod_cast hB
    have hAB' : 2 * (B:ℝ) * B ≤ A * A := by exact_mod_cast hAB
    by_contra hc
    push_neg at hc
    have h1 : (A:ℝ) < Real.sqrt 2 * (-B) := by linarith
    have h2 : (A:ℝ) * A < (Real.sqrt 2 * (-B)) * (Real.sqrt 2 * (-B)) :=
      mul_self_lt_mul_self hA' h1
    nlinarith
  · have hA' : (A:ℝ) < 0 := by exact_mod_cast hA
    have hB' : (0:ℝ) ≤ B := by exact_mod_cast hB
    have hAB' : (A:ℝ) * A ≤ 2 * B * B := by exact_mod_cast hAB
    by_contra hc
    push_neg at hc
    have h1 : Real.sqrt 2 * B < -(A:ℝ) := by linarith
    have h2 : (Real.sqrt 2 * B) * (Real.sqrt 2 * B) < (-(A:ℝ)) * (-A) :=
      mul_self_lt_mul_self (by positivity) h1
    nlinarith

def stabList : List SV := [
  ⟨⟨-2, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, -1, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-2, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0⟩, ⟨-2, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, -1, 0⟩⟩,
  ⟨⟨-1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, -1, 0⟩⟩,
  ⟨⟨-1, 0, -1, 0⟩, ⟨1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, -1, 0⟩, ⟨-1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨-1, 0, -1, 0⟩⟩,
  ⟨⟨-1, 0, -1, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-2, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, -1, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, -1, 0⟩⟩,
  ⟨⟨-1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, -1, 0⟩⟩,
  ⟨⟨0, 0, 0, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 1, 0⟩⟩,
  ⟨⟨-1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 1, 0⟩⟩,
  ⟨⟨0, 0, 0, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 1, 0⟩⟩,
  ⟨⟨0, 0, 0, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 1, 0⟩⟩,
  ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨1, 0, -1, 0⟩⟩,
  ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨-1, 0, 1, 0⟩⟩,
  ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨1, 0, 1, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨1, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨-1, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨-1, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 1, 0⟩, ⟨-1, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩, ⟨-1, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨-1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, -1, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨1, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨⟨-1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩]

def tblH0 : List (ℕ × ℕ) := [(1, 7), (0, 1), (5, 1), (9, 7), (8, 7), (2, 7), (7, 1), (6, 7), (4, 1), (3, 1), (22, 1), (17, 1), (19, 1), (20, 1), (21, 1), (27, 7), (18, 1), (11, 7), (16, 7), (12, 7), (13, 7), (14, 7), (10, 7), (25, 1), (40, 1), (23, 7), (46, 1), (15, 1), (48, 1), (49, 1), (39, 1), (45, 1), (47, 1), (38, 1), (41, 1), (42, 1), (44, 1), (43, 1), (33, 7), (30, 7), (24, 7), (34, 7), (35, 7), (37, 7), (36, 7), (31, 7), (26, 7), (32, 7), (28, 7), (29, 7), (58, 3), (53, 7), (59, 5), (51, 1), (56, 1), (57, 1), (54, 7), (55, 7), (50, 5), (52, 3)]

def tblH1 : List (ℕ × ℕ) := [(2, 7), (5, 1), (0, 1), (13, 7), (14, 7), (1, 7), (16, 1), (18, 1), (21, 1), (20, 1), (22, 1), (12, 1), (11, 7), (3, 1), (4, 1), (32, 7), (6, 7), (19, 1), (7, 7), (17, 7), (9, 7), (8, 7), (10, 7), (35, 1), (37, 1), (42, 1), (44, 1), (47, 1), (49, 1), (48, 1), (31, 1), (30, 7), (15, 1), (34, 1), (33, 7), (23, 7), (46, 1), (24, 7), (41, 1), (45, 1), (43, 1), (38, 7), (25, 7), (40, 7), (26, 7), (39, 7), (36, 7), (27, 7), (29, 7), (28, 7), (54, 1), (57, 1), (59, 1), (55, 1), (50, 7), (53, 7), (58, 1), (51, 7), (56, 7), (52, 7)]

def tblS0 : List (ℕ × ℕ) := [(0, 0), (6, 0), (2, 0), (3, 2), (4, 0), (16, 0), (9, 0), (1, 0), (23, 0), (7, 0), (24, 0), (11, 0), (12, 0), (13, 2), (14, 0), (15, 2), (20, 0), (33, 0), (5, 0), (34, 0), (18, 0), (35, 0), (37, 0), (27, 0), (29, 0), (8, 0), (10, 0), (25, 0), (50, 0), (26, 0), (30, 2), (31, 2), (32, 2), (39, 0), (45, 0), (47, 0), (53, 0), (48, 0), (17, 0), (38, 0), (36, 0), (19, 0), (21, 0), (46, 0), (22, 0), (41, 0), (55, 0), (42, 0), (44, 0), (54, 0), (52, 0), (28, 0), (51, 0), (56, 0), (59, 0), (58, 0), (40, 0), (49, 0), (43, 0), (57, 0)]

def tblS1 : List (ℕ × ℕ) := [(0, 0), (1, 0), (11, 0), (3, 0), (4, 2), (17, 0), (6, 0), (7, 0), (8, 2), (9, 0), (24, 0), (14, 0), (2, 0), (30, 0), (12, 0), (15, 2), (33, 0), (21, 0), (38, 0), (5, 0), (39, 0), (19, 0), (40, 0), (23, 2), (29, 0), (25, 2), (10, 0), (27, 2), (51, 2), (26, 0), (32, 0), (13, 0), (31, 0), (35, 0), (16, 0), (34, 0), (54, 0), (36, 0), (42, 0), (47, 0), (49, 0), (18, 0), (41, 0), (44, 0), (56, 0), (20, 0), (22, 0), (45, 0), (53, 0), (46, 0), (28, 2), (52, 2), (50, 2), (59, 0), (55, 0), (37, 0), (57, 0), (43, 0), (48, 0), (58, 0)]

def tblSdg0 : List (ℕ × ℕ) := [(0, 0), (7, 0), (2, 0), (3, 6), (4, 0), (18, 0), (1, 0), (9, 0), (25, 0), (6, 0), (26, 0), (11, 0), (12, 0), (13, 6), (14, 0), (15, 6), (5, 0), (38, 0), (20, 0), (41, 0), (16, 0), (42, 0), (44, 0), (8, 0), (10, 0), (27, 0), (29, 0), (23, 0), (51, 0), (24, 0), (30, 6), (31, 6), (32, 6), (17, 0), (19, 0), (21, 0), (40, 0), (22, 0), (39, 0), (33, 0), (56, 0), (45, 0), (47, 0), (58, 0), (48, 0), (34, 0), (43, 0), (35, 0), (37, 0), (57, 0), (28, 0), (52, 0), (50, 0), (36, 0), (49, 0), (46, 0), (53, 0), (59, 0), (55, 0), (54, 0)]

def tblSdg1 : List (ℕ × ℕ) := [(0, 0), (1, 0), (12, 0), (3, 0), (4, 6), (19, 0), (6, 0), (7, 0), (8, 6), (9, 0), (26, 0), (2, 0), (14, 0), (31, 0), (11, 0), (15, 6), (34, 0), (5, 0), (41, 0), (21, 0), (45, 0), (17, 0), (46, 0), (23, 6), (10, 0), (25, 6), (29, 0), (27, 6), (50, 6), (24, 0), (13, 0), (32, 0), (30, 0), (16, 0), (35, 0), (33, 0), (37, 0), (55, 0), (18, 0), (20, 0), (22, 0), (42, 0), (38, 0), (57, 0), (43, 0), (47, 0), (49, 0), (39, 0), (58, 0), (40, 0), (52, 6), (28, 6), (51, 6), (48, 0), (36, 0), (54, 0), (44, 0), (56, 0), (59, 0), (53, 0)]

def tblX0 : List (ℕ × ℕ) := [(3, 0), (1, 0), (13, 0), (0, 0), (15, 0), (5, 0), (7, 2), (6, 6), (8, 0), (9, 4), (28, 0), (30, 0), (31, 0), (2, 0), (32, 0), (4, 0), (18, 2), (17, 0), (16, 6), (19, 0), (20, 4), (21, 0), (49, 0), (25, 2), (51, 2), (23, 6), (50, 6), (27, 4), (10, 0), (52, 4), (11, 0), (12, 0), (14, 0), (38, 2), (41, 2), (42, 2), (43, 2), (57, 2), (33, 6), (39, 4), (46, 0), (34, 6), (35, 6), (36, 6), (54, 6), (45, 4), (40, 0), (47, 4), (59, 4), (22, 0), (26, 2), (24, 6), (29, 4), (58, 4), (44, 2), (56, 2), (55, 6), (37, 6), (53, 4), (48, 4)]

def tblX1 : List (ℕ × ℕ) := [(4, 0), (8, 0), (2, 0), (15, 0), (0, 0), (5, 0), (23, 0), (25, 0), (1, 0), (27, 0), (28, 0), (12, 2), (11, 6), (13, 0), (14, 4), (3, 0), (16, 0), (19, 2), (18, 0), (17, 6), (20, 0), (21, 4), (48, 0), (6, 0), (50, 0), (7, 0), (51, 0), (9, 0), (10, 0), (52, 0), (31, 2), (30, 6), (32, 4), (34, 2), (33, 6), (35, 4), (43, 2), (44, 0), (41, 2), (45, 2), (58, 2), (38, 6), (42, 4), (36, 6), (37, 0), (39, 6), (53, 6), (47, 4), (22, 0), (59, 4), (24, 0), (26, 0), (29, 0), (46, 2), (57, 4), (56, 6), (55, 2), (54, 4), (40, 6), (49, 4)]

def tblZ0 : List (ℕ × ℕ) := [(0, 0), (9, 0), (2, 0), (3, 4), (4, 0), (20, 0), (7, 0), (6, 0), (27, 0), (1, 0), (29, 0), (11, 0), (12, 0), (13, 4), (14, 0), (15, 4), (18, 0), (39, 0), (16, 0), (45, 0), (5, 0), (47, 0), (48, 0), (25, 0), (26, 0), (23, 0), (24, 0), (8, 0), (52, 0), (10, 0), (30, 4), (31, 4), (32, 4), (38, 0), (41, 0), (42, 0), (56, 0), (44, 0), (33, 0), (17, 0), (53, 0), (34, 0), (35, 0), (55, 0), (37, 0), (19, 0), (58, 0), (21, 0), (22, 0), (59, 0), (51, 0), (50, 0), (28, 0), (40, 0), (57, 0), (43, 0), (36, 0), (54, 0), (46, 0), (49, 0)]

def tblZ1 : List (ℕ × ℕ) := [(0, 0), (1, 0), (14, 0), (3, 0), (4, 4), (21, 0), (6, 0), (7, 0), (8, 4), (9, 0), (29, 0), (12, 0), (11, 0), (32, 0), (2, 0), (15, 4), (35, 0), (19, 0), (42, 0), (17, 0), (47, 0), (5, 0), (49, 0), (23, 4), (26, 0), (25, 4), (24, 0), (27, 4), (52, 4), (10, 0), (31, 0), (30, 0), (13, 0), (34, 0), (33, 0), (16, 0), (55, 0), (54, 0), (41, 0), (45, 0), (46, 0), (38, 0), (18, 0), (56, 0), (57, 0), (39, 0), (40, 0), (20, 0), (59, 0), (22, 0), (51, 4), (50, 4), (28, 4), (58, 0), (37, 0), (36, 0), (43, 0), (44, 0), (53, 0), (48, 0)]

def tblCX01 : List (ℕ × ℕ) := [(0, 0), (10, 0), (2, 0), (15, 0), (4, 0), (5, 0), (24, 0), (26, 0), (28, 0), (29, 0), (1, 0), (11, 0), (12, 0), (13, 0), (14, 0), (3, 0), (16, 0), (36, 0), (18, 0), (43, 0), (20, 0), (47, 0), (48, 0), (50, 0), (6, 0), (51, 0), (7, 0), (52, 0), (8, 0), (9, 0), (31, 2), (30, 6), (32, 4), (53, 0), (46, 0), (42, 0), (17, 0), (44, 0), (40, 0), (56, 0), (38, 0), (58, 0), (35, 0), (19, 0), (37, 0), (55, 0), (34, 0), (21, 0), (22, 0), (49, 0), (23, 0), (25, 0), (27, 0), (33, 0), (54, 0), (45, 0), (39, 0), (57, 0), (41, 0), (59, 0)]

def tblCX10 : List (ℕ × ℕ) := [(0, 0), (1, 0), (10, 0), (3, 0), (15, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (2, 0), (24, 0), (26, 0), (28, 0), (29, 0), (4, 0), (36, 0), (17, 0), (43, 0), (19, 0), (47, 0), (21, 0), (49, 0), (25, 2), (11, 0), (23, 6), (12, 0), (27, 4), (13, 0), (14, 0), (51, 2), (50, 6), (52, 4), (54, 0), (37, 0), (55, 0), (16, 0), (34, 0), (44, 0), (45, 0), (46, 0), (57, 0), (56, 0), (18, 0), (38, 0), (39, 0), (40, 0), (20, 0), (48, 0), (22, 0), (31, 2), (30, 6), (32, 4), (53, 0), (33, 0), (35, 0), (42, 0), (41, 0), (58, 0), (59, 0)]

def tblCZ : List (ℕ × ℕ) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (22, 0), (6, 0), (7, 0), (27, 0), (9, 0), (29, 0), (11, 0), (12, 0), (32, 0), (14, 0), (15, 4), (37, 0), (40, 0), (44, 0), (46, 0), (48, 0), (49, 0), (5, 0), (25, 0), (26, 0), (23, 0), (24, 0), (8, 0), (28, 0), (10, 0), (31, 0), (30, 0), (13, 0), (36, 0), (55, 0), (54, 0), (33, 0), (16, 0), (56, 0), (53, 0), (17, 0), (43, 0), (57, 0), (41, 0), (18, 0), (58, 0), (19, 0), (59, 0), (20, 0), (21, 0), (50, 0), (51, 0), (52, 0), (39, 0), (35, 0), (34, 0), (38, 0), (42, 0), (45, 0), (47, 0)]

def RH (G : SV → SV) (s t : SV) : Prop := SV.map ZW.sq2 (G s) = SV.map ZW.two t
def RG (G : SV → SV) (s t : SV) : Prop := G s = t
instance (G : SV → SV) : DecidableRel (RH G) := fun s t => by unfold RH; infer_instance
instance (G : SV → SV) : DecidableRel (RG G) := fun s t => by unfold RG; infer_instance

def tcheck (R : SV → SV → Prop) [DecidableRel R] (tb : List (ℕ × ℕ)) : Bool :=
  (List.range 60).all fun i =>
    decide ((tb.getD i (0, 0)).1 < 60) &&
    decide (R (stabList.getD i SV.zero)
      (SV.map (ZW.mwk (tb.getD i (0, 0)).2) (stabList.getD (tb.getD i (0, 0)).1 SV.zero)))

def bcheck : Bool :=
  (List.range 60).all fun i =>
    decide (goodAB (6 - (zinner (stabList.getD i SV.zero)).P) (4 - (zinner (stabList.getD i SV.zero)).Q))


noncomputable def emb (s : SV) : Amp 2 := fun x => ι (s.get (x 0) (x 1)) / 2

lemma get_map (f : ZW → ZW) (s : SV) (i j : Fin 2) : (s.map f).get i j = f (s.get i j) := by
  unfold SV.get SV.map; split_ifs <;> rfl

lemma emb_map_mwk (k : ℕ) (s : SV) : emb (SV.map (ZW.mwk k) s) = omega ^ k • emb s := by
  funext x
  simp only [emb, Pi.smul_apply, smul_eq_mul, get_map, ι_mwk]
  ring

lemma g_S0 (s : SV) : (Gate.S (0 : Fin 2)).mat.mulVec (emb s) = emb (gS0 s) := by
  funext x; rw [mulVec_S]; simp only [emb]
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    simp [h0, h1, SV.get, gS0, ι_mwk, omega_sq] <;> ring

lemma g_S1 (s : SV) : (Gate.S (1 : Fin 2)).mat.mulVec (emb s) = emb (gS1 s) := by
  funext x; rw [mulVec_S]; simp only [emb]
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    simp [h0, h1, SV.get, gS1, ι_mwk, omega_sq] <;> ring

lemma omega_six : omega ^ 6 = -Complex.I := by
  rw [show omega ^ 6 = omega ^ 4 * omega ^ 2 by ring, omega_four, omega_sq]; ring

lemma g_Sdg0 (s : SV) : (Gate.Sdg (0 : Fin 2)).mat.mulVec (emb s) = emb (gSdg0 s) := by
  funext x; rw [mulVec_Sdg]; simp only [emb]
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    simp [h0, h1, SV.get, gSdg0, ι_mwk, omega_six] <;> ring

lemma g_Sdg1 (s : SV) : (Gate.Sdg (1 : Fin 2)).mat.mulVec (emb s) = emb (gSdg1 s) := by
  funext x; rw [mulVec_Sdg]; simp only [emb]
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    simp [h0, h1, SV.get, gSdg1, ι_mwk, omega_six] <;> ring

lemma g_Z0 (s : SV) : (Gate.Z (0 : Fin 2)).mat.mulVec (emb s) = emb (gZ0 s) := by
  funext x; rw [mulVec_Z]; simp only [emb]
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    simp [h0, h1, SV.get, gZ0, ι_neg] <;> ring

lemma g_Z1 (s : SV) : (Gate.Z (1 : Fin 2)).mat.mulVec (emb s) = emb (gZ1 s) := by
  funext x; rw [mulVec_Z]; simp only [emb]
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    simp [h0, h1, SV.get, gZ1, ι_neg] <;> ring

lemma g_X0 (s : SV) : (Gate.X (0 : Fin 2)).mat.mulVec (emb s) = emb (gX0 s) := by
  funext x; rw [mulVec_X]; simp only [emb]
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    simp [h0, h1, SV.get, gX0, Function.update_apply]

lemma g_X1 (s : SV) : (Gate.X (1 : Fin 2)).mat.mulVec (emb s) = emb (gX1 s) := by
  funext x; rw [mulVec_X]; simp only [emb]
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    simp [h0, h1, SV.get, gX1, Function.update_apply]

lemma g_CX01 (s : SV) : (Gate.CNOT (0 : Fin 2) 1).mat.mulVec (emb s) = emb (gCX01 s) := by
  funext x; rw [mulVec_CNOT (by decide)]; simp only [emb]
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    simp [h0, h1, SV.get, gCX01, Function.update_apply]

lemma g_CX10 (s : SV) : (Gate.CNOT (1 : Fin 2) 0).mat.mulVec (emb s) = emb (gCX10 s) := by
  funext x; rw [mulVec_CNOT (by decide)]; simp only [emb]
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    simp [h0, h1, SV.get, gCX10, Function.update_apply]

lemma g_CZ01 (s : SV) : (Gate.CZ (0 : Fin 2) 1).mat.mulVec (emb s) = emb (gCZ s) := by
  funext x; rw [mulVec_CZ (by decide)]; simp only [emb]
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    simp [h0, h1, SV.get, gCZ, ι_neg] <;> ring

lemma g_CZ10 (s : SV) : (Gate.CZ (1 : Fin 2) 0).mat.mulVec (emb s) = emb (gCZ s) := by
  funext x; rw [mulVec_CZ (by decide)]; simp only [emb]
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    simp [h0, h1, SV.get, gCZ, ι_neg] <;> ring

lemma H_finish (s t : SV) (G : SV → SV) (h : RH G s t) (i j : Fin 2) :
    ι ((G s).get i j) / 2 / (Real.sqrt 2 : ℂ) = ι (t.get i j) / 2 := by
  have h1 := congrArg (fun u => ι (u.get i j)) h
  simp only [get_map, ι_sq2, ι_two] at h1
  rw [div_div, div_eq_div_iff (mul_ne_zero two_ne_zero sqrt2_ne_zero) two_ne_zero]
  linear_combination (Real.sqrt 2 : ℂ) * h1 - ι ((G s).get i j) * sqrt2_sq

lemma g_H0 (s t : SV) (h : RH gH0 s t) : (Gate.H (0 : Fin 2)).mat.mulVec (emb s) = emb t := by
  funext x
  rw [mulVec_H]
  have e : (emb s (Function.update x 0 0) + (if x 0 = 0 then 1 else -1) * emb s (Function.update x 0 1)) =
      ι ((gH0 s).get (x 0) (x 1)) / 2 := by
    simp only [emb]
    rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
      simp [h0, h1, SV.get, gH0, Function.update_apply, ι_add, ι_sub] <;> ring
  rw [e, H_finish s t gH0 h]
  rfl

lemma g_H1 (s t : SV) (h : RH gH1 s t) : (Gate.H (1 : Fin 2)).mat.mulVec (emb s) = emb t := by
  funext x
  rw [mulVec_H]
  have e : (emb s (Function.update x 1 0) + (if x 1 = 0 then 1 else -1) * emb s (Function.update x 1 1)) =
      ι ((gH1 s).get (x 0) (x 1)) / 2 := by
    simp only [emb]
    rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
      simp [h0, h1, SV.get, gH1, Function.update_apply, ι_add, ι_sub] <;> ring
  rw [e, H_finish s t gH1 h]
  rfl

lemma ctrl_self (c : Fin 2) (g : Matrix (Fin 2) (Fin 2) ℂ) : controlled c c g = 1 := by
  ext x y; simp [controlled, Matrix.one_apply]

theorem tc_H0 : tcheck (RH gH0) tblH0 = true := by decide +kernel
theorem tc_H1 : tcheck (RH gH1) tblH1 = true := by decide +kernel
theorem tc_S0 : tcheck (RG gS0) tblS0 = true := by decide +kernel
theorem tc_S1 : tcheck (RG gS1) tblS1 = true := by decide +kernel
theorem tc_Sdg0 : tcheck (RG gSdg0) tblSdg0 = true := by decide +kernel
theorem tc_Sdg1 : tcheck (RG gSdg1) tblSdg1 = true := by decide +kernel
theorem tc_X0 : tcheck (RG gX0) tblX0 = true := by decide +kernel
theorem tc_X1 : tcheck (RG gX1) tblX1 = true := by decide +kernel
theorem tc_Z0 : tcheck (RG gZ0) tblZ0 = true := by decide +kernel
theorem tc_Z1 : tcheck (RG gZ1) tblZ1 = true := by decide +kernel
theorem tc_CX01 : tcheck (RG gCX01) tblCX01 = true := by decide +kernel
theorem tc_CX10 : tcheck (RG gCX10) tblCX10 = true := by decide +kernel
theorem tc_CZ : tcheck (RG gCZ) tblCZ = true := by decide +kernel
theorem bc : bcheck = true := by decide +kernel

def Inv (v : Amp 2) : Prop :=
  ∃ i, i < 60 ∧ ∃ k : ℕ, v = omega ^ k • emb (stabList.getD i SV.zero)

lemma step (g : Gate 2) (R : SV → SV → Prop) [DecidableRel R] (tb : List (ℕ × ℕ))
    (hc : tcheck R tb = true) (hg : ∀ s t, R s t → g.mat.mulVec (emb s) = emb t)
    (v : Amp 2) (hv : Inv v) : Inv (g.mat.mulVec v) := by
  obtain ⟨i, hi, k, rfl⟩ := hv
  have h := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hj, hR⟩ := h
  refine ⟨_, hj, k + (tb.getD i (0, 0)).2, ?_⟩
  rw [Matrix.mulVec_smul, hg _ _ hR, emb_map_mwk, smul_smul, pow_add]

lemma stepG (g : Gate 2) (G : SV → SV) (tb : List (ℕ × ℕ))
    (hc : tcheck (RG G) tb = true) (hg : ∀ s, g.mat.mulVec (emb s) = emb (G s))
    (v : Amp 2) (hv : Inv v) : Inv (g.mat.mulVec v) :=
  step g (RG G) tb hc (fun s t h => by rw [hg s]; exact congrArg emb h) v hv

lemma gate_inv (g : Gate 2) (hg : g.isT = false) (v : Amp 2) (hv : Inv v) :
    Inv (g.mat.mulVec v) := by
  cases g with
  | H q =>
    fin_cases q
    · exact step _ _ _ tc_H0 g_H0 v hv
    · exact step _ _ _ tc_H1 g_H1 v hv
  | S q =>
    fin_cases q
    · exact stepG _ _ _ tc_S0 g_S0 v hv
    · exact stepG _ _ _ tc_S1 g_S1 v hv
  | Sdg q =>
    fin_cases q
    · exact stepG _ _ _ tc_Sdg0 g_Sdg0 v hv
    · exact stepG _ _ _ tc_Sdg1 g_Sdg1 v hv
  | T q => simp [Gate.isT] at hg
  | Tdg q => simp [Gate.isT] at hg
  | X q =>
    fin_cases q
    · exact stepG _ _ _ tc_X0 g_X0 v hv
    · exact stepG _ _ _ tc_X1 g_X1 v hv
  | Z q =>
    fin_cases q
    · exact stepG _ _ _ tc_Z0 g_Z0 v hv
    · exact stepG _ _ _ tc_Z1 g_Z1 v hv
  | CNOT c t =>
    fin_cases c <;> fin_cases t
    · show Inv ((controlled 0 0 matX).mulVec v)
      rw [ctrl_self, Matrix.one_mulVec]; exact hv
    · exact stepG _ _ _ tc_CX01 g_CX01 v hv
    · exact stepG _ _ _ tc_CX10 g_CX10 v hv
    · show Inv ((controlled 1 1 matX).mulVec v)
      rw [ctrl_self, Matrix.one_mulVec]; exact hv
  | CZ c t =>
    fin_cases c <;> fin_cases t
    · show Inv ((controlled 0 0 matZ).mulVec v)
      rw [ctrl_self, Matrix.one_mulVec]; exact hv
    · exact stepG _ _ _ tc_CZ g_CZ01 v hv
    · exact stepG _ _ _ tc_CZ g_CZ10 v hv
    · show Inv ((controlled 1 1 matZ).mulVec v)
      rw [ctrl_self, Matrix.one_mulVec]; exact hv

lemma run_inv (C : Circuit 2) (hC : Circuit.IsClifford C) : ∀ v, Inv v → Inv (run C v) := by
  induction C with
  | nil => intro v hv; exact hv
  | cons g C ih =>
    intro v hv
    have hg : g.isT = false := hC g List.mem_cons_self
    have hC' : Circuit.IsClifford C := fun h hm => hC h (List.mem_cons_of_mem _ hm)
    exact ih hC' _ (gate_inv g hg v hv)

lemma bits2_eq_zero (x : Bits 2) : x = 0 ↔ (x 0 = 0 ∧ x 1 = 0) := by
  constructor
  · intro h; simp [h]
  · rintro ⟨a, b⟩; funext i; fin_cases i <;> simp [a, b]

def s0 : SV := ⟨⟨2, 0, 0, 0⟩, ZW.zero, ZW.zero, ZW.zero⟩

lemma ket0_emb : ket0 2 = emb s0 := by
  funext x
  simp only [ket0, emb, bits2_eq_zero]
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    simp [h0, h1, SV.get, s0, ι, ZW.zero]

lemma ket0_inv : Inv (ket0 2) := by
  refine ⟨0, by norm_num, 4, ?_⟩
  have e : stabList.getD 0 SV.zero = ⟨⟨-2, 0, 0, 0⟩, ZW.zero, ZW.zero, ZW.zero⟩ := rfl
  rw [e, omega_four, ket0_emb]
  funext x
  simp only [emb, Pi.smul_apply, smul_eq_mul]
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    simp [h0, h1, SV.get, s0, ι, ZW.zero]

lemma sum_four (f : Bits 2 → ℂ) :
    (∑ z, f z) = (f ![0, 0] + f ![0, 1]) + (f ![1, 0] + f ![1, 1]) := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm f, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

lemma inner_emb (s : SV) :
    ∑ x : Bits 2, star (emb s x) * magicT 2 x = ι (zinner s) / 4 := by
  rw [sum_four]
  simp only [emb, magicT, weight, Fin.sum_univ_two, star_div₀, ι_conj, SV.get, zinner,
    ι_add, ι_mw, ι_mwk]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.isValue,
    ite_true, one_ne_zero, ite_false, Fin.val_zero, Fin.val_one, star_ofNat]
  rw [sqrt2_sq]
  ring

lemma normSq_omega_pow (k : ℕ) : Complex.normSq (star (omega ^ k)) = 1 := by
  rw [Complex.star_def, Complex.normSq_conj, map_pow]
  have h : (Complex.normSq omega : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, star_omega_mul_omega]
  have h' : Complex.normSq omega = 1 := by exact_mod_cast h
  rw [h', one_pow]

lemma inv_bound (v : Amp 2) (hv : Inv v) :
    Complex.normSq (∑ x : Bits 2, star (v x) * magicT 2 x) ≤ (3 + 2 * Real.sqrt 2) / 8 := by
  obtain ⟨i, hi, k, rfl⟩ := hv
  have e : ∑ x : Bits 2, star ((omega ^ k • emb (stabList.getD i SV.zero)) x) * magicT 2 x =
      star (omega ^ k) * (ι (zinner (stabList.getD i SV.zero)) / 4) := by
    rw [← inner_emb, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Pi.smul_apply, smul_eq_mul, star_mul']
    ring
  rw [e, Complex.normSq_mul, normSq_omega_pow, one_mul, Complex.normSq_div, normSq_ι]
  have h4 : Complex.normSq (4 : ℂ) = 16 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal]; norm_num
  rw [h4]
  have h := List.all_eq_true.mp bc i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq] at h
  have hg := good_le _ _ h
  push_cast at hg
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith

def t1 : SV := ⟨⟨0, 1, 0, -1⟩, ZW.zero, ⟨0, 1, 0, -1⟩, ZW.zero⟩
def t2 : SV := ⟨⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩

lemma plus_out : Circuit.out ([Gate.H 0, Gate.H 1] : Circuit 2) = emb t2 := by
  rw [output, ket0_emb]
  show (Gate.H (1 : Fin 2)).mat.mulVec ((Gate.H (0 : Fin 2)).mat.mulVec (emb s0)) = emb t2
  rw [g_H0 s0 t1 (by decide), g_H1 t1 t2 (by decide)]

theorem main : (∀ φ : PEqualBQP.Amp 2, PEqualBQP.IsStabilizerState φ → Complex.normSq (∑ x : PEqualBQP.Bits 2, star (φ x) * PEqualBQP.magicT 2 x) ≤ (3 + 2 * Real.sqrt 2) / 8) ∧ (∃ φ : PEqualBQP.Amp 2, PEqualBQP.IsStabilizerState φ ∧ Complex.normSq (∑ x : PEqualBQP.Bits 2, star (φ x) * PEqualBQP.magicT 2 x) = (3 + 2 * Real.sqrt 2) / 8) := by
  constructor
  · rintro φ ⟨C, hC, rfl⟩
    apply inv_bound
    rw [output]
    exact run_inv C hC _ ket0_inv
  · refine ⟨Circuit.out ([Gate.H 0, Gate.H 1] : Circuit 2),
      ⟨_, by simp [Circuit.IsClifford, Gate.isT], rfl⟩, ?_⟩
    rw [plus_out, inner_emb, Complex.normSq_div, normSq_ι]
    have h4 : Complex.normSq (4 : ℂ) = 16 := by
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal]; norm_num
    have hP : (zinner t2).P = 6 := by decide
    have hQ : (zinner t2).Q = 4 := by decide
    rw [h4, hP, hQ]
    push_cast
    ring

end PEqualBQP.Outside.L_sim_28

theorem PEqualBQP.Outside.L_sim_28 : (∀ φ : PEqualBQP.Amp 2, PEqualBQP.IsStabilizerState φ → Complex.normSq (∑ x : PEqualBQP.Bits 2, star (φ x) * PEqualBQP.magicT 2 x) ≤ (3 + 2 * Real.sqrt 2) / 8) ∧ (∃ φ : PEqualBQP.Amp 2, PEqualBQP.IsStabilizerState φ ∧ Complex.normSq (∑ x : PEqualBQP.Bits 2, star (φ x) * PEqualBQP.magicT 2 x) = (3 + 2 * Real.sqrt 2) / 8) :=
  PEqualBQP.Outside.L_sim_28.main
