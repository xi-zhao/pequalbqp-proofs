import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sim_5

/-- The six lines through (1,0), (0,1), (1,±1), (1,±i) form the zero set. -/
def sextic (a b : ℂ) := a*b*(a^4-b^4)

def cone (v : Amp 1) := sextic (v 0) (v 1) = 0

theorem scale (v : Amp 1) (h : cone v) (c : ℂ) : cone (c • v) := by
  change sextic (c * v 0) (c * v 1) = 0
  rw [show sextic (c * v 0) (c * v 1) = c^6*sextic (v 0) (v 1) by unfold sextic; ring,h, mul_zero]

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

theorem step (g : Gate 1) (hg : g.isT = false) (v : Amp 1) (h : cone v) :
    cone (g.mat.mulVec v) := by
  have i4 : Complex.I^4 = 1 := by rw [show 4 = 2*2 from rfl,pow_mul,Complex.I_sq]; norm_num
  have off : (0 : Bits 1) ≠ 1 := by decide
  unfold cone at *
  rw [row,row]
  cases g <;> simp only [Gate.isT,Bool.true_eq_false] at hg
  all_goals
    simp only [Gate.mat,onQubit,controlled,Matrix.of_apply,Subsingleton.elim (α := Fin 1) _ (0 : Fin 1),
      ne_eq, not_true_eq_false, IsEmpty.forall_iff, implies_true, ite_true, ite_false,
      off,Ne.symm off,Pi.zero_apply,Pi.one_apply,matH,matS,matSdg,matX,matZ, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul,one_mul,add_zero,zero_add,neg_div]
  · rw [hadamard,h,mul_zero]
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

theorem invariant (C : Circuit 1) (hc : C.IsClifford) : cone C.out := by
  have aux (D : Circuit 1) (hd : D.IsClifford) (A : Op 1) (ha : cone (A.mulVec (ket0 1))) :
      cone ((D.foldl (fun M g => g.mat * M) A).mulVec (ket0 1)) := by
    induction D generalizing A with
    | nil => exact ha
    | cons g D ih =>
      refine ih (fun t ht => hd t (List.mem_cons_of_mem _ ht)) (g.mat * A) ?_
      rw [← Matrix.mulVec_mulVec]
      exact step _ (hd g List.mem_cons_self) _ ha
  apply aux C hc 1
  simp [cone,sextic,ket0,show (1 : Bits 1) ≠ 0 by decide]

theorem outside : ¬ cone (magicT 1) := by
  have r : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  have sq : omega ^ 2 = Complex.I := by
    have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [omega,div_pow,hs]
    apply (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).2
    linear_combination Complex.I_sq
  have p : omega ^ 4 = -1 := by rw [show 4 = 2*2 from rfl,pow_mul,sq,Complex.I_sq]
  have w : omega ≠ 0 := by intro e; rw [e] at p; norm_num at p
  have nz : (1 / (Real.sqrt 2 : ℂ)) ^ 4 - (omega / (Real.sqrt 2 : ℂ)) ^ 4 ≠ 0 := by
    rw [div_pow,div_pow,p,one_pow,← sub_div]
    exact div_ne_zero (by norm_num) (pow_ne_zero _ r)
  simp only [cone,sextic,magicT,weight,Fin.sum_univ_one,Pi.zero_apply,Pi.one_apply,
    Fin.val_zero,Fin.val_one,pow_zero,pow_one]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero one_ne_zero r) (div_ne_zero w r)) nz

end PEqualBQP.Outside.L_sim_5

theorem PEqualBQP.Outside.L_sim_5 : ¬ PEqualBQP.StabRankLE (PEqualBQP.magicT 1) 1 := by
  rintro ⟨c,u,h,e⟩
  rw [Fintype.sum_unique] at e
  obtain ⟨C,m,t⟩ := h default
  apply PEqualBQP.Outside.L_sim_5.outside
  rw [e,t]
  exact PEqualBQP.Outside.L_sim_5.scale _ (PEqualBQP.Outside.L_sim_5.invariant C m) _
