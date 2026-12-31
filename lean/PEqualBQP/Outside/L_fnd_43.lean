import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_fnd_43
open PEqualBQP

lemma sum_bits_eq_update {n : ℕ} (q : Fin n) (x : Bits n) (f : Bits n → ℂ)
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

lemma onQubit_mulVec {n : ℕ} (q : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ)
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

lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

lemma Z_mulVec {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.Z q).mat.mulVec v x = if x q = 0 then v x else - v x := by
  change Matrix.mulVec (onQubit q matZ) v x = _
  rw [onQubit_mulVec]
  rcases fin2_cases (x q) with h | h
  · have e : Function.update x q 0 = x := by rw [← h]; exact Function.update_eq_self q x
    rw [h, e]; simp [matZ]
  · have e : Function.update x q 1 = x := by rw [← h]; exact Function.update_eq_self q x
    rw [h, e]; simp [matZ]

lemma X_mulVec {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.X q).mat.mulVec v x =
      if x q = 0 then v (Function.update x q 1) else v (Function.update x q 0) := by
  change Matrix.mulVec (onQubit q matX) v x = _
  rw [onQubit_mulVec]
  rcases fin2_cases (x q) with h | h
  · rw [h]; simp [matX]
  · rw [h]; simp [matX]

lemma CNOT_mulVec {n : ℕ} (c t : Fin n) (hct : c ≠ t) (v : Amp n) (x : Bits n) :
    (Gate.CNOT c t).mat.mulVec v x =
      if x c = 0 then v x else (Gate.X t).mat.mulVec v x := by
  by_cases h : x c = 0
  · rw [if_pos h]
    simp only [Gate.mat, controlled, Matrix.mulVec, dotProduct, Matrix.of_apply, if_neg hct, if_pos h]
    simp
  · rw [if_neg h]
    simp only [Gate.mat, controlled, Matrix.mulVec, dotProduct, Matrix.of_apply, if_neg hct, if_neg h,
      onQubit]

noncomputable def c : ℂ := 1 / (Real.sqrt 2 : ℂ)

lemma H_mulVec {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.H q).mat.mulVec v x =
      if x q = 0 then c * v (Function.update x q 0) + c * v (Function.update x q 1)
      else c * v (Function.update x q 0) - c * v (Function.update x q 1) := by
  change Matrix.mulVec (onQubit q matH) v x = _
  rw [onQubit_mulVec]
  rcases fin2_cases (x q) with h | h
  · rw [h]; simp [matH, c]
  · rw [h]; simp [matH, c]; ring

lemma bits4_eq (x y : Bits 4) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2, h3⟩
    funext i; fin_cases i <;> assumption

lemma bits2_eq (x y : Bits 2) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1⟩
    funext i; fin_cases i <;> assumption

noncomputable def vf (u : Bits 2) : Amp 4 := fun x =>
  if x 2 = x 0 + x 1 + x 3 ∧ x 0 + x 3 = u 0 ∧ x 1 + x 3 = u 1 then c else 0

lemma ket_inp (u : Bits 2) (y : Bits 4) :
    ket (fun i : Fin 4 => if h : i.val < 2 then u ⟨i.val, h⟩ else 0) y =
      if y 0 = u 0 ∧ y 1 = u 1 ∧ y 2 = 0 ∧ y 3 = 0 then 1 else 0 := by
  simp only [ket, bits4_eq]
  rfl



lemma step1 (u : Bits 2) :
    (Gate.CNOT (0 : Fin 4) 2).mat.mulVec (ket (fun i : Fin 4 => if h : i.val < 2 then u ⟨i.val, h⟩ else 0)) =
      fun y => if y 0 = u 0 ∧ y 1 = u 1 ∧ y 2 = u 0 ∧ y 3 = 0 then 1 else 0 := by
  funext y
  rw [CNOT_mulVec _ _ (by decide), X_mulVec]
  simp only [ket_inp, Function.update_apply]
  rcases fin2_cases (u 0) with a | a <;> rcases fin2_cases (u 1) with b | b <;>
  rcases fin2_cases (y 0) with h0 | h0 <;> rcases fin2_cases (y 1) with h1 | h1 <;>
    rcases fin2_cases (y 2) with h2 | h2 <;> rcases fin2_cases (y 3) with h3 | h3 <;>
    simp [a, b, h0, h1, h2, h3]

lemma step2 (u : Bits 2) :
    (Gate.CNOT (1 : Fin 4) 2).mat.mulVec (fun y => if y 0 = u 0 ∧ y 1 = u 1 ∧ y 2 = u 0 ∧ y 3 = 0 then 1 else 0) =
      fun y => if y 0 = u 0 ∧ y 1 = u 1 ∧ y 2 = u 0 + u 1 ∧ y 3 = 0 then 1 else 0 := by
  funext y
  rw [CNOT_mulVec _ _ (by decide), X_mulVec]
  simp only [Function.update_apply]
  rcases fin2_cases (u 0) with a | a <;> rcases fin2_cases (u 1) with b | b <;>
  rcases fin2_cases (y 0) with h0 | h0 <;> rcases fin2_cases (y 1) with h1 | h1 <;>
    rcases fin2_cases (y 2) with h2 | h2 <;> rcases fin2_cases (y 3) with h3 | h3 <;>
    simp [a, b, h0, h1, h2, h3]

lemma step3 (u : Bits 2) :
    (Gate.H (3 : Fin 4)).mat.mulVec (fun y => if y 0 = u 0 ∧ y 1 = u 1 ∧ y 2 = u 0 + u 1 ∧ y 3 = 0 then 1 else 0) =
      fun y => if y 0 = u 0 ∧ y 1 = u 1 ∧ y 2 = u 0 + u 1 then c else 0 := by
  funext y
  rw [H_mulVec]
  simp only [Function.update_apply]
  rcases fin2_cases (u 0) with a | a <;> rcases fin2_cases (u 1) with b | b <;>
  rcases fin2_cases (y 0) with h0 | h0 <;> rcases fin2_cases (y 1) with h1 | h1 <;>
    rcases fin2_cases (y 2) with h2 | h2 <;> rcases fin2_cases (y 3) with h3 | h3 <;>
    simp [a, b, h0, h1, h2, h3]

lemma step4 (u : Bits 2) :
    (Gate.CNOT (3 : Fin 4) 0).mat.mulVec (fun y => if y 0 = u 0 ∧ y 1 = u 1 ∧ y 2 = u 0 + u 1 then c else 0) =
      fun y => if y 0 + y 3 = u 0 ∧ y 1 = u 1 ∧ y 2 = u 0 + u 1 then c else 0 := by
  funext y
  rw [CNOT_mulVec _ _ (by decide), X_mulVec]
  simp only [Function.update_apply]
  rcases fin2_cases (u 0) with a | a <;> rcases fin2_cases (u 1) with b | b <;>
  rcases fin2_cases (y 0) with h0 | h0 <;> rcases fin2_cases (y 1) with h1 | h1 <;>
    rcases fin2_cases (y 2) with h2 | h2 <;> rcases fin2_cases (y 3) with h3 | h3 <;>
    simp [a, b, h0, h1, h2, h3]

lemma step5 (u : Bits 2) :
    (Gate.CNOT (3 : Fin 4) 1).mat.mulVec (fun y => if y 0 + y 3 = u 0 ∧ y 1 = u 1 ∧ y 2 = u 0 + u 1 then c else 0) =
      fun y => if y 0 + y 3 = u 0 ∧ y 1 + y 3 = u 1 ∧ y 2 = u 0 + u 1 then c else 0 := by
  funext y
  rw [CNOT_mulVec _ _ (by decide), X_mulVec]
  simp only [Function.update_apply]
  rcases fin2_cases (u 0) with a | a <;> rcases fin2_cases (u 1) with b | b <;>
  rcases fin2_cases (y 0) with h0 | h0 <;> rcases fin2_cases (y 1) with h1 | h1 <;>
    rcases fin2_cases (y 2) with h2 | h2 <;> rcases fin2_cases (y 3) with h3 | h3 <;>
    simp [a, b, h0, h1, h2, h3]

lemma step6 (u : Bits 2) :
    (Gate.CNOT (3 : Fin 4) 2).mat.mulVec (fun y => if y 0 + y 3 = u 0 ∧ y 1 + y 3 = u 1 ∧ y 2 = u 0 + u 1 then c else 0) =
      vf u := by
  funext y
  rw [CNOT_mulVec _ _ (by decide), X_mulVec]
  simp only [Function.update_apply, vf]
  rcases fin2_cases (u 0) with a | a <;> rcases fin2_cases (u 1) with b | b <;>
  rcases fin2_cases (y 0) with h0 | h0 <;> rcases fin2_cases (y 1) with h1 | h1 <;>
    rcases fin2_cases (y 2) with h2 | h2 <;> rcases fin2_cases (y 3) with h3 | h3 <;>
    simp [a, b, h0, h1, h2, h3]

lemma enc_v (u : Bits 2) : (Circuit.mat ([PEqualBQP.Gate.CNOT 0 2, PEqualBQP.Gate.CNOT 1 2, PEqualBQP.Gate.H 3, PEqualBQP.Gate.CNOT 3 0, PEqualBQP.Gate.CNOT 3 1, PEqualBQP.Gate.CNOT 3 2] : Circuit 4)).mulVec (PEqualBQP.ket (fun i : Fin 4 => if h : i.val < 2 then u ⟨i.val, h⟩ else 0)) = vf u := by
  simp only [Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one, ← Matrix.mulVec_mulVec]
  rw [step1, step2, step3, step4, step5, step6]


def b0 (u : Bits 2) : Bits 4 := ![u 0, u 1, u 0 + u 1, 0]
def b1 (u : Bits 2) : Bits 4 := ![u 0 + 1, u 1 + 1, u 0 + u 1 + 1, 1]

lemma vf_eq (u : Bits 2) : vf u = fun x => (if x = b0 u then c else 0) + (if x = b1 u then c else 0) := by
  funext x
  simp only [vf, bits4_eq, b0, b1]
  rcases fin2_cases (u 0) with a | a <;> rcases fin2_cases (u 1) with b | b <;>
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    rcases fin2_cases (x 2) with h2 | h2 <;> rcases fin2_cases (x 3) with h3 | h3 <;>
    simp [a, b, h0, h1, h2, h3]

lemma sum_vf (u : Bits 2) (g : Amp 4) :
    ∑ x : Bits 4, star (vf u x) * g x = star c * (g (b0 u) + g (b1 u)) := by
  rw [vf_eq]
  simp only [star_add, add_mul, Finset.sum_add_distrib]
  simp [apply_ite, ite_mul, mul_add]

lemma star_c : star c = c := by
  simp [c, Complex.conj_ofReal]

lemma cc : star c * (c + c) = 1 := by
  rw [star_c, c]
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h0; rw [h0] at h; norm_num at h
  field_simp
  rw [h]; norm_num

end PEqualBQP.Outside.L_fnd_43

open PEqualBQP PEqualBQP.Outside.L_fnd_43

theorem PEqualBQP.Outside.L_fnd_43 : let enc : PEqualBQP.Circuit 4 := [PEqualBQP.Gate.CNOT 0 2, PEqualBQP.Gate.CNOT 1 2, PEqualBQP.Gate.H 3, PEqualBQP.Gate.CNOT 3 0, PEqualBQP.Gate.CNOT 3 1, PEqualBQP.Gate.CNOT 3 2]; let v : PEqualBQP.Bits 2 → PEqualBQP.Amp 4 := fun u => enc.mat.mulVec (PEqualBQP.ket (fun i : Fin 4 => if h : i.val < 2 then u ⟨i.val, h⟩ else 0)); let SX : PEqualBQP.Op 4 := (PEqualBQP.Gate.X 0).mat * (PEqualBQP.Gate.X 1).mat * (PEqualBQP.Gate.X 2).mat * (PEqualBQP.Gate.X 3).mat; let SZ : PEqualBQP.Op 4 := (PEqualBQP.Gate.Z 0).mat * (PEqualBQP.Gate.Z 1).mat * (PEqualBQP.Gate.Z 2).mat * (PEqualBQP.Gate.Z 3).mat; enc.IsClifford ∧ (∀ u w : PEqualBQP.Bits 2, ∑ x : PEqualBQP.Bits 4, star (v u x) * v w x = if u = w then 1 else 0) ∧ (∀ u : PEqualBQP.Bits 2, SX.mulVec (v u) = v u ∧ SZ.mulVec (v u) = v u) ∧ (∀ (q : Fin 4) (E : PEqualBQP.Op 4), (E = (PEqualBQP.Gate.X q).mat ∨ E = (PEqualBQP.Gate.Z q).mat ∨ E = (PEqualBQP.Gate.X q).mat * (PEqualBQP.Gate.Z q).mat) → ∀ u w : PEqualBQP.Bits 2, ∑ x : PEqualBQP.Bits 4, star (v u x) * (E.mulVec (v w) x) = 0) := by
  intro enc v SX SZ
  have hv : ∀ u, v u = vf u := fun u => enc_v u
  have hcl : enc.IsClifford := by simp [enc, Circuit.IsClifford, Gate.isT]
  clear_value v
  refine ⟨hcl, ?_, ?_, ?_⟩
  · intro u w
    rw [hv, hv, sum_vf]
    rcases fin2_cases (u 0) with a | a <;> rcases fin2_cases (u 1) with b | b <;>
    rcases fin2_cases (w 0) with a' | a' <;> rcases fin2_cases (w 1) with b' | b' <;>
      simp [vf, b0, b1, bits2_eq, a, b, a', b'] <;> exact cc
  · intro u
    rw [hv]
    constructor
    all_goals
      funext x
      simp only [SX, SZ, ← Matrix.mulVec_mulVec, X_mulVec, Z_mulVec, Function.update_apply]
      rcases fin2_cases (u 0) with a | a <;> rcases fin2_cases (u 1) with b | b <;>
      rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
        rcases fin2_cases (x 2) with h2 | h2 <;> rcases fin2_cases (x 3) with h3 | h3 <;>
        simp [vf, a, b, h0, h1, h2, h3]
  · intro q E hE u w
    rw [hv, hv, sum_vf]
    rcases hE with rfl | rfl | rfl <;> fin_cases q <;>
    simp only [← Matrix.mulVec_mulVec, X_mulVec, Z_mulVec, Function.update_apply] <;>
    rcases fin2_cases (u 0) with a | a <;> rcases fin2_cases (u 1) with b | b <;>
    rcases fin2_cases (w 0) with a' | a' <;> rcases fin2_cases (w 1) with b' | b' <;>
      simp [vf, b0, b1, a, b, a', b']
