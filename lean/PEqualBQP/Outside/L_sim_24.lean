import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_sim_24
open PEqualBQP

noncomputable def psi : Fin 6 → Amp 1 := ![
  (fun x : PEqualBQP.Bits 1 => if x 0 = 0 then (1 : ℂ) else 0),
  (fun x : PEqualBQP.Bits 1 => if x 0 = 0 then (0 : ℂ) else 1),
  (fun _ : PEqualBQP.Bits 1 => (1 : ℂ) / (Real.sqrt 2 : ℂ)),
  (fun x : PEqualBQP.Bits 1 => if x 0 = 0 then (1 : ℂ) / (Real.sqrt 2 : ℂ) else -1 / (Real.sqrt 2 : ℂ)),
  (fun x : PEqualBQP.Bits 1 => if x 0 = 0 then (1 : ℂ) / (Real.sqrt 2 : ℂ) else Complex.I / (Real.sqrt 2 : ℂ)),
  (fun x : PEqualBQP.Bits 1 => if x 0 = 0 then (1 : ℂ) / (Real.sqrt 2 : ℂ) else -Complex.I / (Real.sqrt 2 : ℂ))]

theorem row (U : Op 1) (v : Amp 1) (x : Bits 1) :
    U.mulVec v x = U x 0*v 0 + U x 1*v 1 := by
  let e : Fin 2 ≃ Bits 1 := ⟨fun b _ => b,fun x => x 0,fun _ => rfl,
    fun x => funext (fun i => congrArg x (Subsingleton.elim 0 i))⟩
  rw [Matrix.mulVec,dotProduct,← Equiv.sum_comp e,Fin.sum_univ_two]
  rfl

theorem ext1 (v w : Amp 1) (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  funext x
  have hx : x = 0 ∨ x = 1 := by
    have : x = fun _ => x 0 := funext (fun i => by fin_cases i; rfl)
    rcases (show x 0 = 0 ∨ x 0 = 1 by generalize x 0 = a; fin_cases a <;> simp) with h | h
    · left; rw [this, h]; rfl
    · right; rw [this, h]; rfl
  rcases hx with rfl | rfl <;> assumption


lemma s_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  have : Real.sqrt 2 ≠ 0 := by positivity
  exact_mod_cast this

lemma sq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

lemma sq3 : (Real.sqrt 2 : ℂ) ^ 3 = 2 * (Real.sqrt 2 : ℂ) := by
  rw [pow_succ, sq2]

lemma sq4 : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, sq2]; norm_num

lemma I3 : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq]; ring

lemma I4 : Complex.I ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num

lemma nw : Complex.normSq ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) = 1 := by
  rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num), Complex.normSq_apply]
  simp

lemma nwb : Complex.normSq ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) = 1 := by
  rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num), Complex.normSq_apply]
  simp

lemma step_H (i : Fin 6) : ∃ ph : ℂ, ∃ j : Fin 6, Complex.normSq ph = 1 ∧
    (Gate.H (0 : Fin 1)).mat.mulVec (psi i) = ph • psi j := by
  fin_cases i
  · exact ⟨(1 : ℂ), 2, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(1 : ℂ), 3, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(1 : ℂ), 0, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(1 : ℂ), 1, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨((1 + Complex.I) / (Real.sqrt 2 : ℂ)), 5, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨((1 - Complex.I) / (Real.sqrt 2 : ℂ)), 4, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩

lemma step_S (i : Fin 6) : ∃ ph : ℂ, ∃ j : Fin 6, Complex.normSq ph = 1 ∧
    (Gate.S (0 : Fin 1)).mat.mulVec (psi i) = ph • psi j := by
  fin_cases i
  · exact ⟨(1 : ℂ), 0, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(Complex.I : ℂ), 1, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(1 : ℂ), 4, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(1 : ℂ), 5, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(1 : ℂ), 3, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(1 : ℂ), 2, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩

lemma step_Sdg (i : Fin 6) : ∃ ph : ℂ, ∃ j : Fin 6, Complex.normSq ph = 1 ∧
    (Gate.Sdg (0 : Fin 1)).mat.mulVec (psi i) = ph • psi j := by
  fin_cases i
  · exact ⟨(1 : ℂ), 0, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(-Complex.I : ℂ), 1, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(1 : ℂ), 5, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(1 : ℂ), 4, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(1 : ℂ), 2, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(1 : ℂ), 3, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩

lemma step_X (i : Fin 6) : ∃ ph : ℂ, ∃ j : Fin 6, Complex.normSq ph = 1 ∧
    (Gate.X (0 : Fin 1)).mat.mulVec (psi i) = ph • psi j := by
  fin_cases i
  · exact ⟨(1 : ℂ), 1, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(1 : ℂ), 0, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(1 : ℂ), 2, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(-1 : ℂ), 3, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(Complex.I : ℂ), 5, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(-Complex.I : ℂ), 4, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩

lemma step_Z (i : Fin 6) : ∃ ph : ℂ, ∃ j : Fin 6, Complex.normSq ph = 1 ∧
    (Gate.Z (0 : Fin 1)).mat.mulVec (psi i) = ph • psi j := by
  fin_cases i
  · exact ⟨(1 : ℂ), 0, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(-1 : ℂ), 1, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(1 : ℂ), 3, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(1 : ℂ), 2, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(1 : ℂ), 5, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩
  · exact ⟨(1 : ℂ), 4, by (first | exact nw | exact nwb | simp), by
    (have hsne := s_ne; apply ext1 <;> rw [row] <;>
      simp [Gate.mat, onQubit, psi, matH, matS, matSdg, matX, matZ] <;> (try field_simp) <;>
      (try ring_nf) <;> (try simp only [sq2, sq3, sq4, Complex.I_sq, I3, I4]) <;> (try ring_nf))⟩

lemma ctrl_id (c t : Fin 1) (m : Matrix (Fin 2) (Fin 2) ℂ) : (controlled c t m : Op 1) = 1 := by
  ext x y
  simp [controlled, Subsingleton.elim c t, Matrix.one_apply]

lemma step (g : Gate 1) (hg : g.isT = false) (i : Fin 6) : ∃ ph : ℂ, ∃ j : Fin 6,
    Complex.normSq ph = 1 ∧ g.mat.mulVec (psi i) = ph • psi j := by
  cases g with
  | H q => obtain rfl := Subsingleton.elim q 0; exact step_H i
  | S q => obtain rfl := Subsingleton.elim q 0; exact step_S i
  | Sdg q => obtain rfl := Subsingleton.elim q 0; exact step_Sdg i
  | T q => simp [Gate.isT] at hg
  | Tdg q => simp [Gate.isT] at hg
  | X q => obtain rfl := Subsingleton.elim q 0; exact step_X i
  | Z q => obtain rfl := Subsingleton.elim q 0; exact step_Z i
  | CNOT c t => exact ⟨1, i, by simp, by simp [Gate.mat, ctrl_id]⟩
  | CZ c t => exact ⟨1, i, by simp, by simp [Gate.mat, ctrl_id]⟩

def P (v : Amp 1) : Prop := ∃ c : ℂ, ∃ i : Fin 6, Complex.normSq c = 1 ∧ v = c • psi i

lemma P_step (g : Gate 1) (hg : g.isT = false) (v : Amp 1) (hv : P v) : P (g.mat.mulVec v) := by
  obtain ⟨c, i, hc, rfl⟩ := hv
  obtain ⟨ph, j, hph, h⟩ := step g hg i
  exact ⟨c * ph, j, by rw [Complex.normSq_mul, hc, hph, one_mul],
    by rw [Matrix.mulVec_smul, h, smul_smul]⟩

lemma aux (D : Circuit 1) (hd : D.IsClifford) (A : Op 1) (hA : P (A.mulVec (ket0 1))) :
    P ((D.foldl (fun M g => g.mat * M) A).mulVec (ket0 1)) := by
  induction D generalizing A with
  | nil => exact hA
  | cons g D ih =>
    rw [List.foldl_cons]
    apply ih (fun t ht => hd t (List.mem_cons_of_mem _ ht))
    rw [← Matrix.mulVec_mulVec]
    exact P_step g (hd g List.mem_cons_self) _ hA

lemma base : P ((1 : Op 1).mulVec (ket0 1)) := by
  refine ⟨1, 0, by simp, ?_⟩
  rw [Matrix.one_mulVec, one_smul]
  have off : (1 : Bits 1) ≠ 0 := by decide
  apply ext1 <;> simp [ket0, psi, off]

end PEqualBQP.Outside.L_sim_24

open PEqualBQP.Outside.L_sim_24 in
theorem PEqualBQP.Outside.L_sim_24 : ∀ v : PEqualBQP.Amp 1, PEqualBQP.IsStabilizerState v → ∃ c : ℂ, Complex.normSq c = 1 ∧ (v = c • (fun x : PEqualBQP.Bits 1 => if x 0 = 0 then (1 : ℂ) else 0) ∨ v = c • (fun x : PEqualBQP.Bits 1 => if x 0 = 0 then (0 : ℂ) else 1) ∨ v = c • (fun _ : PEqualBQP.Bits 1 => (1 : ℂ) / (Real.sqrt 2 : ℂ)) ∨ v = c • (fun x : PEqualBQP.Bits 1 => if x 0 = 0 then (1 : ℂ) / (Real.sqrt 2 : ℂ) else -1 / (Real.sqrt 2 : ℂ)) ∨ v = c • (fun x : PEqualBQP.Bits 1 => if x 0 = 0 then (1 : ℂ) / (Real.sqrt 2 : ℂ) else Complex.I / (Real.sqrt 2 : ℂ)) ∨ v = c • (fun x : PEqualBQP.Bits 1 => if x 0 = 0 then (1 : ℂ) / (Real.sqrt 2 : ℂ) else -Complex.I / (Real.sqrt 2 : ℂ))) := by
  rintro v ⟨C, hC, rfl⟩
  obtain ⟨c, i, hc, hv⟩ := aux C hC 1 base
  refine ⟨c, hc, ?_⟩
  fin_cases i
  · exact Or.inl hv
  · exact Or.inr (Or.inl hv)
  · exact Or.inr (Or.inr (Or.inl hv))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hv)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv))))
