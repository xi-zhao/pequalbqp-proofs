import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_bar_29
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

def pt (i j : Fin 2) : Bits 2 := ![i, j]

lemma bits2_eq (x y : Bits 2) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1⟩
    funext i; fin_cases i <;> assumption

lemma on0 (g : Matrix (Fin 2) (Fin 2) ℂ) (v : Amp 2) (i j : Fin 2) :
    (onQubit 0 g).mulVec v (pt i j) = g i 0 * v (pt 0 j) + g i 1 * v (pt 1 j) := by
  rw [onQubit_mulVec]
  have e0 : Function.update (pt i j) 0 0 = pt 0 j := by
    rw [bits2_eq]; simp [pt]
  have e1 : Function.update (pt i j) 0 1 = pt 1 j := by
    rw [bits2_eq]; simp [pt]
  rw [e0, e1]; simp [pt]

lemma on1 (g : Matrix (Fin 2) (Fin 2) ℂ) (v : Amp 2) (i j : Fin 2) :
    (onQubit 1 g).mulVec v (pt i j) = g j 0 * v (pt i 0) + g j 1 * v (pt i 1) := by
  rw [onQubit_mulVec]
  have e0 : Function.update (pt i j) 1 0 = pt i 0 := by
    rw [bits2_eq]; simp [pt]
  have e1 : Function.update (pt i j) 1 1 = pt i 1 := by
    rw [bits2_eq]; simp [pt]
  rw [e0, e1]; simp [pt]

def Inv (v : Amp 2) : Prop :=
  v (pt 0 0) * v (pt 1 1) = v (pt 0 1) * v (pt 1 0) ∧
    ¬ (v (pt 0 0) = 0 ∧ v (pt 0 1) = 0 ∧ v (pt 1 0) = 0 ∧ v (pt 1 1) = 0)

def det2 (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := g 0 0 * g 1 1 - g 0 1 * g 1 0

lemma inv_on0 (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : det2 g ≠ 0) (v : Amp 2) (hv : Inv v) :
    Inv ((onQubit 0 g).mulVec v) := by
  obtain ⟨hd, hnz⟩ := hv
  simp only [Inv, on0]
  refine ⟨?_, ?_⟩
  · linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0) * hd
  · rintro ⟨h1, h2, h3, h4⟩
    apply hnz
    unfold det2 at hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (g 0 0 * g 1 1 - g 0 1 * g 1 0) * v (pt 0 0) = 0 := by
        linear_combination (g 1 1) * h1 - (g 0 1) * h3
      exact (mul_eq_zero.mp this).resolve_left hg
    · have : (g 0 0 * g 1 1 - g 0 1 * g 1 0) * v (pt 0 1) = 0 := by
        linear_combination (g 1 1) * h2 - (g 0 1) * h4
      exact (mul_eq_zero.mp this).resolve_left hg
    · have : (g 0 0 * g 1 1 - g 0 1 * g 1 0) * v (pt 1 0) = 0 := by
        linear_combination (g 0 0) * h3 - (g 1 0) * h1
      exact (mul_eq_zero.mp this).resolve_left hg
    · have : (g 0 0 * g 1 1 - g 0 1 * g 1 0) * v (pt 1 1) = 0 := by
        linear_combination (g 0 0) * h4 - (g 1 0) * h2
      exact (mul_eq_zero.mp this).resolve_left hg

lemma inv_on1 (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : det2 g ≠ 0) (v : Amp 2) (hv : Inv v) :
    Inv ((onQubit 1 g).mulVec v) := by
  obtain ⟨hd, hnz⟩ := hv
  simp only [Inv, on1]
  refine ⟨?_, ?_⟩
  · linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0) * hd
  · rintro ⟨h1, h2, h3, h4⟩
    apply hnz
    unfold det2 at hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (g 0 0 * g 1 1 - g 0 1 * g 1 0) * v (pt 0 0) = 0 := by
        linear_combination (g 1 1) * h1 - (g 0 1) * h2
      exact (mul_eq_zero.mp this).resolve_left hg
    · have : (g 0 0 * g 1 1 - g 0 1 * g 1 0) * v (pt 0 1) = 0 := by
        linear_combination (g 0 0) * h2 - (g 1 0) * h1
      exact (mul_eq_zero.mp this).resolve_left hg
    · have : (g 0 0 * g 1 1 - g 0 1 * g 1 0) * v (pt 1 0) = 0 := by
        linear_combination (g 1 1) * h3 - (g 0 1) * h4
      exact (mul_eq_zero.mp this).resolve_left hg
    · have : (g 0 0 * g 1 1 - g 0 1 * g 1 0) * v (pt 1 1) = 0 := by
        linear_combination (g 0 0) * h4 - (g 1 0) * h3
      exact (mul_eq_zero.mp this).resolve_left hg

lemma inv_onQ (q : Fin 2) (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : det2 g ≠ 0) (v : Amp 2) (hv : Inv v) :
    Inv ((onQubit q g).mulVec v) := by
  fin_cases q
  · exact inv_on0 g hg v hv
  · exact inv_on1 g hg v hv

lemma sqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  have : Real.sqrt 2 ≠ 0 := by positivity
  exact_mod_cast this

lemma omega_ne : omega ≠ 0 := by
  unfold omega
  apply div_ne_zero _ sqrt2_ne
  intro h
  have := congrArg Complex.re h
  simp at this

lemma det_H : det2 matH ≠ 0 := by
  unfold det2 matH
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have : 1 / (Real.sqrt 2 : ℂ) * (-1 / (Real.sqrt 2 : ℂ)) - 1 / (Real.sqrt 2 : ℂ) * (1 / (Real.sqrt 2 : ℂ)) = -1 := by
    field_simp
    linear_combination h2
  rw [this]; norm_num

lemma det_S : det2 matS ≠ 0 := by simp [det2, matS]
lemma det_Sdg : det2 matSdg ≠ 0 := by simp [det2, matSdg]
lemma det_T : det2 matT ≠ 0 := by simp [det2, matT, omega_ne]
lemma det_Tdg : det2 matTdg ≠ 0 := by simp [det2, matTdg, omega_ne]
lemma det_X : det2 matX ≠ 0 := by simp [det2, matX]
lemma det_Z : det2 matZ ≠ 0 := by simp [det2, matZ]

lemma inv_gate (g : Gate 2)
    (hg : (∀ a b : Fin 2, g = Gate.CNOT a b → a = b) ∧ (∀ a b : Fin 2, g = Gate.CZ a b → a = b))
    (v : Amp 2) (hv : Inv v) : Inv (g.mat.mulVec v) := by
  cases g with
  | H q => exact inv_onQ q _ det_H v hv
  | S q => exact inv_onQ q _ det_S v hv
  | Sdg q => exact inv_onQ q _ det_Sdg v hv
  | T q => exact inv_onQ q _ det_T v hv
  | Tdg q => exact inv_onQ q _ det_Tdg v hv
  | X q => exact inv_onQ q _ det_X v hv
  | Z q => exact inv_onQ q _ det_Z v hv
  | CNOT a b =>
    have hab := hg.1 a b rfl
    subst hab
    have h1 : (Gate.CNOT a a).mat = (1 : Op 2) := by
      ext x y; simp [Gate.mat, controlled, Matrix.one_apply]
    rw [h1, Matrix.one_mulVec]; exact hv
  | CZ a b =>
    have hab := hg.2 a b rfl
    subst hab
    have h1 : (Gate.CZ a a).mat = (1 : Op 2) := by
      ext x y; simp [Gate.mat, controlled, Matrix.one_apply]
    rw [h1, Matrix.one_mulVec]; exact hv

lemma inv_fold (C : Circuit 2)
    (hC : ∀ g ∈ C, (∀ a b : Fin 2, g = Gate.CNOT a b → a = b) ∧ (∀ a b : Fin 2, g = Gate.CZ a b → a = b)) :
    ∀ U : Op 2, Inv (U.mulVec (ket0 2)) →
      Inv ((C.foldl (fun U g => g.mat * U) U).mulVec (ket0 2)) := by
  induction C with
  | nil => intro U hU; simpa using hU
  | cons g C ih =>
    intro U hU
    simp only [List.foldl_cons]
    apply ih (fun g' hg' => hC g' (List.mem_cons_of_mem g hg'))
    rw [← Matrix.mulVec_mulVec]
    exact inv_gate g (hC g List.mem_cons_self) _ hU

lemma inv_ket0 : Inv (ket0 2) := by
  simp [Inv, ket0, pt, bits2_eq]

end PEqualBQP.Outside.L_bar_29

open PEqualBQP PEqualBQP.Outside.L_bar_29

theorem PEqualBQP.Outside.L_bar_29 : ¬ (∃ (C : PEqualBQP.Circuit 2) (c : ℂ), (∀ g ∈ C, (∀ a b : Fin 2, g = PEqualBQP.Gate.CNOT a b → a = b) ∧ (∀ a b : Fin 2, g = PEqualBQP.Gate.CZ a b → a = b)) ∧ PEqualBQP.Circuit.out C = c • (fun x : PEqualBQP.Bits 2 => if x (0 : Fin 2) = x (1 : Fin 2) then (1 : ℂ) / (Real.sqrt 2 : ℂ) else 0)) := by
  rintro ⟨C, c, hC, hout⟩
  have hI : Inv (Circuit.out C) := by
    unfold Circuit.out Circuit.mat
    apply inv_fold C hC
    rw [Matrix.one_mulVec]; exact inv_ket0
  rw [hout] at hI
  obtain ⟨hd, hnz⟩ := hI
  simp only [Pi.smul_apply, smul_eq_mul, pt, Matrix.cons_val_zero, Matrix.cons_val_one] at hd hnz
  simp at hd hnz
  exact hnz hd
