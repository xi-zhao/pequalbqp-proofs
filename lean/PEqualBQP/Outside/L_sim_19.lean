import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sim_19

/-- The six lines through (1,0), (0,1), (1,±1), (1,±i) form the zero set. -/
def sextic (a b : ℂ) := a*b*(a^4-b^4)

-- The sextic invariant and gate reduction are adapted from L_sim_5.lean
-- in pequalbqp-proofs (Apache-2.0). Here the invariant also tracks normalization.
def normalized (v : Amp 1) :=
  sextic (v 0) (v 1) = 0 ∧ Complex.normSq (v 0) + Complex.normSq (v 1) = 1

private lemma rootNorm : Complex.normSq (Real.sqrt 2 : ℂ) = 2 := by
  rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private lemma hNorm (r a b : ℂ) (hr : Complex.normSq r = 1/2) :
    Complex.normSq (r*a+r*b) + Complex.normSq (r*a+ -r*b) =
    Complex.normSq a + Complex.normSq b := by
  rw [neg_mul, ← sub_eq_add_neg, ← mul_add, ← mul_sub,
    map_mul, map_mul, hr, Complex.normSq_add, Complex.normSq_sub]
  ring

theorem row (U : Op 1) (v : Amp 1) (x : Bits 1) :
    U.mulVec v x = U x 0*v 0 + U x 1*v 1 := by
  let e : Fin 2 ≃ Bits 1 := ⟨fun b _ => b,fun x => x 0,fun _ => rfl,
    fun x => funext (fun i => congrArg x (Subsingleton.elim 0 i))⟩
  rw [Matrix.mulVec,dotProduct,← Equiv.sum_comp e,Fin.sum_univ_two]
  rfl

theorem hadamard (r a b : ℂ) :
    sextic (r*a+r*b) (r*a+ -r*b) = 8*r^6*sextic a b := by
  unfold sextic
  ring

theorem step (g : Gate 1) (hg : g.isT = false) (v : Amp 1) (h : normalized v) :
    normalized (g.mat.mulVec v) := by
  have i4 : Complex.I^4 = 1 := by rw [show 4 = 2*2 from rfl,pow_mul,Complex.I_sq]; norm_num
  have off : (0 : Bits 1) ≠ 1 := by decide
  unfold normalized at *
  obtain ⟨h,hn⟩ := h
  rw [row,row]
  cases g <;> simp only [Gate.isT,Bool.true_eq_false] at hg
  all_goals
    simp only [Gate.mat,onQubit,controlled,Matrix.of_apply,Subsingleton.elim (α := Fin 1) _ (0 : Fin 1),
      ne_eq, not_true_eq_false, IsEmpty.forall_iff, implies_true, ite_true, ite_false,
      off,Ne.symm off,Pi.zero_apply,Pi.one_apply,matH,matS,matSdg,matX,matZ, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul,one_mul,add_zero,zero_add,neg_div]
  · constructor
    · rw [hadamard,h,mul_zero]
    · rw [hNorm _ _ _ (by rw [Complex.normSq_div, rootNorm, map_one]), hn]
  all_goals
    refine ⟨?_, by simpa [map_mul, add_comm] using hn⟩
  · unfold sextic at *
    rw [mul_pow,i4,one_mul]
    linear_combination Complex.I*h
  · unfold sextic at *
    rw [mul_pow,show (-Complex.I)^4=Complex.I^4 by ring,i4,one_mul]
    linear_combination -Complex.I*h
  · unfold sextic at *
    linear_combination -h
  · unfold sextic at *
    linear_combination -h
  · exact h
  · exact h

theorem invariant (C : Circuit 1) (hc : C.IsClifford) : normalized C.out := by
  have aux (D : Circuit 1) (hd : D.IsClifford) (A : Op 1) (ha : normalized (A.mulVec (ket0 1))) :
      normalized ((D.foldl (fun M g => g.mat * M) A).mulVec (ket0 1)) := by
    induction D generalizing A with
    | nil => exact ha
    | cons g D ih =>
      refine ih (fun t ht => hd t (List.mem_cons_of_mem _ ht)) (g.mat * A) ?_
      rw [← Matrix.mulVec_mulVec]
      exact step _ (hd g List.mem_cons_self) _ ha
  apply aux C hc 1
  simp [normalized,sextic,ket0,show (1 : Bits 1) ≠ 0 by decide]

open Complex

private lemma omega_norm : normSq omega = 1 := by
  rw [omega, normSq_div, rootNorm, normSq_add]
  norm_num

private lemma equator (a p : ℂ) (h : normSq a + normSq (p*a) = 1)
    (hp : normSq p = 1) (hpr : (star p * omega).re ≤ Real.sqrt 2 / 2) :
    normSq ((star a + star (p*a) * omega) / (Real.sqrt 2 : ℂ)) ≤
      (2 + Real.sqrt 2) / 4 := by
  rw [map_mul, hp, one_mul] at h
  rw [star_mul, show star a + star a * star p * omega = star a * (1 + star p * omega) by ring,
    normSq_div, rootNorm, map_mul, normSq_add, map_one, one_mul, conj_re,
    map_mul, star_def, normSq_conj, normSq_conj, hp, omega_norm]
  rw [show normSq a = 1/2 by linarith]
  rw [star_def] at hpr
  linarith

private lemma bound (a b : ℂ) (hs : sextic a b = 0) (hn : normSq a + normSq b = 1) :
    normSq ((star a + star b * omega) / (Real.sqrt 2 : ℂ)) ≤
      (2 + Real.sqrt 2) / 4 := by
  have h0 := Real.sqrt_nonneg 2
  have hr : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    apply (div_eq_iff (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne').2
    linear_combination -1/2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hf : a*b*((b-a)*(b+a)*(b-I*a)*(b-(-I)*a)) = 0 := by
    unfold sextic at hs
    linear_combination -hs - a^3*b*(b^2-a^2)*I_sq
  simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at hf
  rcases hf with (ha | hb) | (((hb | hb) | hb) | hb)
  · subst a
    simp only [map_zero,zero_add] at hn
    rw [star_zero,zero_add,normSq_div,rootNorm,map_mul,omega_norm,star_def,normSq_conj,hn]
    linarith
  · subst b
    simp only [map_zero,add_zero] at hn
    rw [star_zero,zero_mul,add_zero,normSq_div,rootNorm,star_def,normSq_conj,hn]
    linarith
  · rw [hb] at hn ⊢
    simpa only [one_mul] using equator a 1 (by simpa using hn) (by simp)
      (by simp [omega,div_ofReal_re,hr])
  · rw [hb] at hn ⊢
    simpa only [neg_one_mul] using equator a (-1) (by simpa using hn) (by simp)
      (by simp [omega,div_ofReal_re,hr]; linarith)
  · rw [hb] at hn ⊢
    exact equator a I hn normSq_I (by simp [omega,div_ofReal_im,hr])
  · rw [hb] at hn ⊢
    exact equator a (-I) hn (by simp)
      (by simp [omega,div_ofReal_im,hr]; linarith)

end PEqualBQP.Outside.L_sim_19

open PEqualBQP PEqualBQP.Outside.L_sim_19

theorem PEqualBQP.Outside.L_sim_19 :
    ∀ φ : PEqualBQP.Amp 1, PEqualBQP.IsStabilizerState φ →
      Complex.normSq (∑ x : PEqualBQP.Bits 1, star (φ x) * PEqualBQP.magicT 1 x) ≤
        (2 + Real.sqrt 2) / 4 := by
  rintro _ ⟨C,hC,rfl⟩
  obtain ⟨hs,hn⟩ := invariant C hC
  let e : Fin 2 ≃ Bits 1 := ⟨fun b _ => b,fun x => x 0,fun _ => rfl,
    fun x => funext (fun i => congrArg x (Subsingleton.elim 0 i))⟩
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]
  change Complex.normSq (star (C.out 0) * magicT 1 0 + star (C.out 1) * magicT 1 1) ≤ _
  simp only [magicT,weight,Fin.sum_univ_one,Pi.zero_apply,Pi.one_apply,Fin.val_zero,
    Fin.val_one,pow_zero,pow_one,← mul_div_assoc,mul_one,← add_div]
  exact bound _ _ hs hn
