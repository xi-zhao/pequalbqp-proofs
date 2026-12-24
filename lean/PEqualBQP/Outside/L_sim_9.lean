import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sim_9
variable {n : ℕ}

/-- A single nonzero scale clears every entry of a Clifford matrix
    into the Gaussian integers, independently of the row and column. -/
def Gaussian (z : ℂ) : Prop := ∃ a b : ℤ, z.re = a ∧ z.im = b

def Scaled (M : Op n) : Prop := ∃ r : ℂ, r ≠ 0 ∧ ∀ x y, Gaussian (r * M x y)

@[simp] theorem gzero : Gaussian 0 := ⟨0,0,by simp,by simp⟩
@[simp] theorem gone : Gaussian 1 := ⟨1,0,by simp,by simp⟩
@[simp] theorem gminus : Gaussian (-1) := ⟨-1,0,by simp,by simp⟩
@[simp] theorem gi : Gaussian Complex.I := ⟨0,1,by simp,by simp⟩
@[simp] theorem gmi : Gaussian (-Complex.I) := ⟨0,-1,by simp,by simp⟩

theorem Gaussian.add {x y : ℂ} (h : Gaussian x) (k : Gaussian y) : Gaussian (x+y) := by
  obtain ⟨a,b,ha,hb⟩ := h
  obtain ⟨c,d,hc,hd⟩ := k
  exact ⟨a+c,b+d,by simp [ha,hc],by simp [hb,hd]⟩

theorem Gaussian.mul {x y : ℂ} (h : Gaussian x) (k : Gaussian y) : Gaussian (x*y) := by
  obtain ⟨a,b,ha,hb⟩ := h
  obtain ⟨c,d,hc,hd⟩ := k
  exact ⟨a*c-b*d,a*d+b*c,by simp [ha,hb,hc,hd],by simp [ha,hb,hc,hd]⟩

theorem gsum {α : Type} (s : Finset α) (f : α → ℂ) (hf : ∀ i, Gaussian (f i)) :
    Gaussian (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hf a).add ih

theorem Scaled.mul {A B : Op n} (hA : Scaled A) (hB : Scaled B) : Scaled (A*B) := by
  obtain ⟨a,ha,h⟩ := hA
  obtain ⟨b,hb,k⟩ := hB
  refine ⟨a*b,mul_ne_zero ha hb,fun x y => ?_⟩
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply gsum
  intro i
  rw [mul_mul_mul_comm]
  exact (h x i).mul (k i y)

theorem root_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'

theorem gate (g : Gate n) (h : g.isT = false) : Scaled g.mat := by
  have single (q : Fin n) (m : Matrix (Fin 2) (Fin 2) ℂ) (hm : ∀ i j, Gaussian (m i j)) :
      Scaled (onQubit q m) := by
    refine ⟨1,one_ne_zero,fun x y => ?_⟩
    simp only [onQubit,Matrix.of_apply,one_mul]
    split
    · exact hm _ _
    · exact gzero
  have double (c t : Fin n) (m : Matrix (Fin 2) (Fin 2) ℂ) (hm : ∀ i j, Gaussian (m i j)) :
      Scaled (controlled c t m) := by
    refine ⟨1,one_ne_zero,fun x y => ?_⟩
    simp only [controlled,Matrix.of_apply,one_mul]
    split_ifs <;> first | exact gone | exact gzero | exact hm _ _
  cases g with
  | T q | Tdg q => contradiction
  | S q => exact single q matS (by intro i j; fin_cases i <;> fin_cases j <;> simp [matS])
  | Sdg q => exact single q matSdg (by intro i j; fin_cases i <;> fin_cases j <;> simp [matSdg])
  | X q => exact single q matX (by intro i j; fin_cases i <;> fin_cases j <;> simp [matX])
  | Z q => exact single q matZ (by intro i j; fin_cases i <;> fin_cases j <;> simp [matZ])
  | CNOT c t => exact double c t matX (by intro i j; fin_cases i <;> fin_cases j <;> simp [matX])
  | CZ c t => exact double c t matZ (by intro i j; fin_cases i <;> fin_cases j <;> simp [matZ])
  | H q =>
    have hm (i j : Fin 2) : Gaussian ((Real.sqrt 2 : ℂ) * matH i j) := by
      fin_cases i <;> fin_cases j <;> simp [matH,div_eq_mul_inv]
    refine ⟨_,root_ne,fun x y => ?_⟩
    simp only [Gate.mat,onQubit,Matrix.of_apply]
    split
    · exact hm _ _
    · simp

theorem clifford (C : Circuit n) (hc : C.IsClifford) : Scaled C.mat := by
  have aux (D : Circuit n) (hd : D.IsClifford) (A : Op n) (ha : Scaled A) :
      Scaled (D.foldl (fun M g => g.mat * M) A) := by
    induction D generalizing A with
    | nil => exact ha
    | cons g D ih =>
      exact ih (fun t ht => hd t (List.mem_cons_of_mem _ ht)) _
        ((gate g (hd g List.mem_cons_self)).mul ha)
  refine aux C hc 1 ⟨1,one_ne_zero,fun x y => ?_⟩
  rw [one_mul,Matrix.one_apply]
  split <;> simp

-- A self-contained descent argument for the irrationality needed below.
private theorem descent (a b : ℕ) (h : a^2 = 2*b^2) : b = 0 := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_contra hn
    have lt : b < a := by
      by_contra! e
      have pos : 0 < b^2 := pow_pos (Nat.pos_of_ne_zero hn) _
      have le := Nat.pow_le_pow_left e 2
      omega
    obtain ⟨c,hc⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ a^2 from ⟨b^2,h⟩)
    have e : b^2 = 2*c^2 := by rw [hc] at h; nlinarith
    have z := ih b lt c e
    omega

private theorem irrational (a b : ℤ) (h : Real.sqrt 2 * b = a) : b = 0 := by
  have e : (a : ℝ)^2 = 2*(b : ℝ)^2 := by
    rw [← h,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have z : a^2 = 2*b^2 := by exact_mod_cast e
  have t : a.natAbs^2 = 2*b.natAbs^2 := by
    simpa only [Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs = 2 from rfl] using
      congrArg Int.natAbs z
  exact Int.natAbs_eq_zero.mp (descent _ _ t)

/-- A Gaussian integer and its rotation by π/4 cannot both be
    Gaussian integers unless they vanish. -/
theorem rotated (z : ℂ) (hz : Gaussian z) (ht : Gaussian (omega*z)) : z = 0 := by
  obtain ⟨a,b,ha,hb⟩ := hz
  obtain ⟨c,d,hc,hd⟩ := ht
  have e : (Real.sqrt 2 : ℂ) * (omega*z) = (1+Complex.I)*z := by
    rw [← mul_assoc,omega,mul_div_cancel₀ _ root_ne]
  have re : Real.sqrt 2 * c = ((a-b : ℤ) : ℝ) := by
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
      Complex.add_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,ha,hb,hc,
      Int.cast_sub,zero_mul,add_zero,zero_add,sub_zero,one_mul] using congrArg Complex.re e
  have im : Real.sqrt 2 * d = ((b+a : ℤ) : ℝ) := by
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
      Complex.add_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,ha,hb,hd,
      Int.cast_add,zero_mul,add_zero,zero_add,one_mul] using congrArg Complex.im e
  rw [irrational _ _ re,Int.cast_zero,mul_zero,Int.cast_sub] at re
  rw [irrational _ _ im,Int.cast_zero,mul_zero,Int.cast_add] at im
  apply Complex.ext
  · rw [ha,Complex.zero_re]; linarith
  · rw [hb,Complex.zero_im]; linarith

/-- For every positive number of qubits, compare the all-zero amplitude
    with the amplitude of a string of weight one. -/
theorem positive (n : ℕ) (hn : 0 < n) : ¬ StabRankLE (magicT n) 1 := by
  rintro ⟨c,φ,stab,eq⟩
  rw [Fintype.sum_unique] at eq
  obtain ⟨C,hC,out⟩ := stab default
  rw [out] at eq
  have amp (x : Bits n) : magicT n x = c default * C.mat x 0 := by
    rw [eq]
    simp [Circuit.out,Matrix.mulVec,dotProduct,ket0,mul_ite]
  let q : Fin n := ⟨0,hn⟩
  let x : Bits n := fun j => if j = q then 1 else 0
  have one : weight x = 1 := by simp [weight,x,apply_ite Fin.val]
  have zero : weight (0 : Bits n) = 0 := by simp [weight]
  have nz : magicT n 0 ≠ 0 := by
    rw [magicT,zero,pow_zero]
    exact div_ne_zero one_ne_zero (pow_ne_zero _ root_ne)
  have ratio : magicT n x = omega * magicT n 0 := by
    simp [magicT,one,zero,div_eq_mul_inv]
  rw [amp] at nz
  have rel : C.mat x 0 = omega * C.mat 0 0 := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul nz)
    rw [← amp,mul_left_comm,← amp,ratio]
  obtain ⟨r,nr,clear⟩ := clifford C hC
  have top := clear x 0
  rw [rel,mul_left_comm] at top
  have gone := (mul_eq_zero.mp (rotated _ (clear 0 0) top)).resolve_left nr
  exact nz (by rw [gone,mul_zero])

end PEqualBQP.Outside.L_sim_9

theorem PEqualBQP.Outside.L_sim_9 : ¬ PEqualBQP.StabRankLE (PEqualBQP.magicT 2) 1 := by
  exact PEqualBQP.Outside.L_sim_9.positive 2 (by decide)
