import PEqualBQP.Defs

-- The invariant and its gatewise proof are adapted from L_bar_4.lean,
-- Copyright 2026 OneMoreBench contributors, Apache-2.0.
-- The lemmas are local here. The two phase-sensitive tests below are new.
namespace PEqualBQP.Outside.L_bar_26

/-- A degree-eight invariant of the linear Clifford action. -/
private def octic (a b : ℂ) := (a^4)^2 + 14*a^4*b^4 + (b^4)^2

private def value (v : Amp 1) := octic (v 0) (v 1)

private theorem row (U : Op 1) (v : Amp 1) (x : Bits 1) :
    U.mulVec v x = U x 0*v 0 + U x 1*v 1 := by
  let e : Fin 2 ≃ Bits 1 := ⟨fun b _ => b,fun x => x 0,fun _ => rfl,
    fun x => funext (fun i => congrArg x (Subsingleton.elim 0 i))⟩
  rw [Matrix.mulVec,dotProduct,← Equiv.sum_comp e,Fin.sum_univ_two]
  rfl

private theorem hadamard (r a b : ℂ) :
    octic (r*a+r*b) (r*a+ -r*b) = 16*r^8*octic a b := by
  unfold octic
  ring

private theorem normalize : 16 * (1/(Real.sqrt 2 : ℂ))^8 = 1 := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [div_pow,one_pow,show 8=2*4 from rfl,pow_mul,hs]
  norm_num

private theorem step (g : Gate 1) (hg : g.isT = false) (v : Amp 1) :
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

private theorem invariant (C : Circuit 1) (hc : C.IsClifford) (v : Amp 1) :
    value (C.mat.mulVec v) = value v := by
  have aux (D : Circuit 1) (hd : D.IsClifford) (A : Op 1) :
      value ((D.foldl (fun M g => g.mat * M) A).mulVec v) = value (A.mulVec v) := by
    induction D generalizing A with
    | nil => rfl
    | cons g D ih =>
      rw [List.foldl_cons,ih (fun t ht => hd t (List.mem_cons_of_mem _ ht)),← Matrix.mulVec_mulVec]
      exact step _ (hd g List.mem_cons_self) _
  simpa only [Circuit.mat,Matrix.one_mulVec] using aux C hc 1

private theorem homogeneous (c : ℂ) (v : Amp 1) :
    value (c • v) = c ^ 8 * value v := by
  simp only [value, octic, Pi.smul_apply, smul_eq_mul]
  ring

-- This phase has fourth power i. The conjugate has fourth power -i.
private theorem fourth :
    Complex.exp (Complex.I * ((Real.pi : ℂ) / 8)) ^ 4 = Complex.I := by
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_pi_div_two_mul_I using 2
  norm_num
  ring

private theorem test (z : ℂ) (hz : z ^ 4 = Complex.I)
    (C : Circuit 1) (c : ℂ) (hc : C.IsClifford)
    (he : let R : Op 1 := Matrix.diagonal (fun x => if x 0 = 0 then 1 else z)
          R * (Gate.X (0 : Fin 1)).mat * Matrix.conjTranspose R = c • C.mat) : False := by
  let R : Op 1 := Matrix.diagonal (fun x => if x 0 = 0 then 1 else z)
  let M := R * (Gate.X (0 : Fin 1)).mat * Matrix.conjTranspose R
  have entry (x y : Bits 1) :
      M x y = (if x 0 = 0 then 1 else z) * (Gate.X (0 : Fin 1)).mat x y *
        star (if y 0 = 0 then 1 else z) := by
    have adj : Matrix.conjTranspose R =
        Matrix.diagonal (fun y => star (if y 0 = 0 then 1 else z)) := by
      ext i j
      by_cases h : i = j <;> simp [R, h, Ne.symm]
    unfold M
    rw [adj, Matrix.mul_diagonal]
    exact congrArg (fun a : ℂ => a * star (if y 0 = 0 then 1 else z))
      (Matrix.diagonal_mul _ _ x y)
  have probe (v : Amp 1) :
      octic (star z * v 1) (z * v 0) = c ^ 8 * value v := by
    have h : value (M.mulVec v) = c ^ 8 * value v := by
      rw [show M = c • C.mat from he, Matrix.smul_mulVec, homogeneous, invariant C hc]
    unfold value at h ⊢
    rw [row, row] at h
    simpa [entry, Gate.mat, onQubit, matX, Subsingleton.elim (α := Fin 1) _ (0 : Fin 1)] using h
  have hstar : star z ^ 4 = -Complex.I := by
    rw [← star_pow, hz]
    simp
  -- The input |0⟩ forces c^8 = -1. The input |0⟩ + |1⟩ contradicts this.
  have c8 : (-1 : ℂ) = c ^ 8 := by
    simpa [value, octic, ket0, show (1 : Bits 1) ≠ 0 by decide, hz, Complex.I_sq]
      using probe (ket0 1)
  have both := probe 1
  simp only [Pi.one_apply, mul_one, value, octic, hz, hstar, ← c8] at both
  norm_num [Complex.I_sq, neg_sq, Complex.I_mul_I, mul_assoc] at both

end PEqualBQP.Outside.L_bar_26

open PEqualBQP PEqualBQP.Outside.L_bar_26

theorem PEqualBQP.Outside.L_bar_26 :
    ¬ (let R : Op 1 := Matrix.diagonal (fun x : Bits 1 =>
        if x (0 : Fin 1) = 0 then (1 : ℂ) else Complex.exp (Complex.I * ((Real.pi : ℂ) / 8)))
      ∃ (C : Circuit 1) (c : ℂ), C.IsClifford ∧
        R * (Gate.X (0 : Fin 1)).mat * Matrix.conjTranspose R = c • C.mat) := by
  rintro ⟨C, c, hc, he⟩
  exact test _ fourth C c hc he
