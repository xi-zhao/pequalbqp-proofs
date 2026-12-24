import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_bar_4

/-- A degree-eight invariant of the linear Clifford action. -/
def octic (a b : ℂ) := (a^4)^2 + 14*a^4*b^4 + (b^4)^2

def value (v : Amp 1) := octic (v 0) (v 1)

theorem row (U : Op 1) (v : Amp 1) (x : Bits 1) :
    U.mulVec v x = U x 0*v 0 + U x 1*v 1 := by
  let e : Fin 2 ≃ Bits 1 := ⟨fun b _ => b,fun x => x 0,fun _ => rfl,
    fun x => funext (fun i => congrArg x (Subsingleton.elim 0 i))⟩
  rw [Matrix.mulVec,dotProduct,← Equiv.sum_comp e,Fin.sum_univ_two]
  rfl

theorem hadamard (r a b : ℂ) :
    octic (r*a+r*b) (r*a+ -r*b) = 16*r^8*octic a b := by
  unfold octic
  ring

theorem normalize : 16 * (1/(Real.sqrt 2 : ℂ))^8 = 1 := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [div_pow,one_pow,show 8=2*4 from rfl,pow_mul,hs]
  norm_num

theorem step (g : Gate 1) (hg : g.isT = false) (v : Amp 1) :
    value (g.mat.mulVec v) = value v := by
  have i4 : Complex.I^4 = 1 := by rw [show 4 = 2*2 from rfl,pow_mul,Complex.I_sq]; norm_num
  have off : (0 : Bits 1) ≠ 1 := by decide
  unfold value
  rw [row,row]
  cases g <;> simp only [Gate.isT,Bool.true_eq_false] at hg
  all_goals
    simp only [Gate.mat,onQubit,controlled,Matrix.of_apply,Subsingleton.elim (α := Fin 1) _ (0 : Fin 1),
      ne_eq, not_true_eq_false, IsEmpty.forall_iff, implies_true, ite_true, ite_false,
      off,Ne.symm off,Pi.zero_apply,Pi.one_apply,matH,matS,matSdg,matX,matZ, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul,one_mul,add_zero,zero_add,neg_div]
  · rw [hadamard,normalize,one_mul]
  · unfold octic
    simp only [mul_pow,i4,one_mul]
  · unfold octic
    simp only [mul_pow,show (-Complex.I)^4=1 by rw [show (-Complex.I)^4=Complex.I^4 by ring,i4],one_mul]
  · unfold octic
    ring
  · unfold octic
    ring

theorem invariant (C : Circuit 1) (hc : C.IsClifford) (v : Amp 1) :
    value (C.mat.mulVec v) = value v := by
  have aux (D : Circuit 1) (hd : D.IsClifford) (A : Op 1) :
      value ((D.foldl (fun M g => g.mat * M) A).mulVec v) = value (A.mulVec v) := by
    induction D generalizing A with
    | nil => rfl
    | cons g D ih =>
      rw [List.foldl_cons,ih (fun t ht => hd t (List.mem_cons_of_mem _ ht)),← Matrix.mulVec_mulVec]
      exact step _ (hd g List.mem_cons_self) _
  simpa only [Circuit.mat,Matrix.one_mulVec] using aux C hc 1

theorem exclude (c : ℂ)
    (h : ∀ v, value ((c • (Gate.T (0 : Fin 1)).mat).mulVec v) = value v) : False := by
  have sq : omega ^ 2 = Complex.I := by
    have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [omega,div_pow,hs]
    apply (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).2
    linear_combination Complex.I_sq
  have p : omega ^ 4 = -1 := by rw [show 4 = 2*2 from rfl,pow_mul,sq,Complex.I_sq]
  have e (v : Amp 1) : octic (c*v 0) (c*omega*v 1) = octic (v 0) (v 1) := by
    have vEq := h v
    unfold value at vEq
    rw [row,row] at vEq
    simpa [Gate.mat,onQubit,matT,Subsingleton.elim (α := Fin 1) _ (0 : Fin 1)] using vEq
  have u : (c^4)^2 = 1 := by
    simpa [octic,ket0,show (1 : Bits 1) ≠ 0 by decide] using e (ket0 1)
  have m := e 1
  simp only [Pi.one_apply,mul_one,octic,mul_pow,p] at m
  have bad : (1:ℂ) = 0 := by
    linear_combination (-1/28:ℂ)*m - (3/7:ℂ)*u
  exact one_ne_zero bad

end PEqualBQP.Outside.L_bar_4

theorem PEqualBQP.Outside.L_bar_4 : ¬ ∃ (C : PEqualBQP.Circuit 1) (c : ℂ), PEqualBQP.Circuit.IsClifford C ∧ PEqualBQP.Circuit.mat C = c • (PEqualBQP.Gate.T (0 : Fin 1)).mat := by
  rintro ⟨C,c,h,e⟩
  have v := PEqualBQP.Outside.L_bar_4.invariant C h
  rw [e] at v
  exact PEqualBQP.Outside.L_bar_4.exclude c v
