import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sim_30

-- Four integral coordinates in the eighth cyclotomic ring.
def Integral (z : ℂ) : Prop :=
  ∃ a b c d : ℤ, z = (a : ℂ) + b * omega + c * omega ^ 2 + d * omega ^ 3

private lemma sqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma sqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

private lemma phase_sq : omega ^ 2 = Complex.I := by
  rw [omega, div_pow, sqrt_sq, add_sq, Complex.I_sq]
  ring

private lemma phase_four : omega ^ 4 = -1 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, phase_sq, Complex.I_sq]

theorem izero : Integral 0 := ⟨0, 0, 0, 0, by simp⟩
theorem ione : Integral 1 := ⟨1, 0, 0, 0, by simp⟩
theorem iphase : Integral omega := ⟨0, 1, 0, 0, by simp⟩

theorem Integral.add {x y : ℂ} (hx : Integral x) (hy : Integral y) : Integral (x + y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨e, f, g, h, rfl⟩ := hy
  refine ⟨a+e, b+f, c+g, d+h, ?_⟩
  push_cast
  ring

-- Reduce all products of degree at least four via omega^4 = -1.
theorem Integral.mul {x y : ℂ} (hx : Integral x) (hy : Integral y) : Integral (x * y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨e, f, g, h, rfl⟩ := hy
  refine ⟨a*e - b*h - c*g - d*f, a*f + b*e - c*h - d*g,
    a*g + b*f + c*e - d*h, a*h + b*g + c*f + d*e, ?_⟩
  push_cast
  linear_combination ((b : ℂ)*h + c*g + d*f + (c*h + d*g)*omega + d*h*omega^2) * phase_four

theorem isum {ι : Type} [Fintype ι] (f : ι → ℂ) (hf : ∀ i, Integral (f i)) :
    Integral (∑ i, f i) := by
  apply Finset.sum_induction
  · exact fun _ _ => Integral.add
  · exact izero
  · exact fun i _ => hf i

theorem ih (i j : Fin 2) : Integral ((Real.sqrt 2 : ℂ) * matH i j) := by
  have ineg : Integral (-1) := ⟨-1, 0, 0, 0, by simp⟩
  fin_cases i <;> fin_cases j <;>
    simp [matH, div_eq_mul_inv, ione, ineg]

open UniformLanguages

variable {w : ℕ}

theorem it (q : Fin w) (x y : Bits w) : Integral ((Gate.T q).mat x y) := by
  simp only [Gate.mat, onQubit, Matrix.of_apply]
  split
  · generalize x q = i
    generalize y q = j
    fin_cases i <;> fin_cases j <;> first | exact ione | exact izero | exact iphase
  · exact izero

theorem icx (c t : Fin w) (x y : Bits w) : Integral ((Gate.CNOT c t).mat x y) := by
  have bit (i j) : Integral (matX i j) := by
    fin_cases i <;> fin_cases j <;> first | exact ione | exact izero
  simp only [Gate.mat, controlled, Matrix.of_apply]
  split_ifs <;> first | exact ione | exact izero | exact bit _ _

theorem iket (x y : Bits w) : Integral (ket x y) := by
  unfold ket
  split <;> first | exact ione | exact izero

theorem ihad (q : Fin w) (x y : Bits w) :
    Integral ((Real.sqrt 2 : ℂ) * (Gate.H q).mat x y) := by
  simp only [Gate.mat, onQubit, Matrix.of_apply]
  split
  · exact ih _ _
  · rw [mul_zero]; exact izero

def had (g : QGate w) : Bool :=
  QGate.casesOn (motive := fun _ => Bool) g (fun _ => false) (fun _ => true)
    (fun _ => false) (fun _ _ => false)

noncomputable def factor (g : QGate w) : ℂ :=
  QGate.casesOn (motive := fun _ => ℂ) g (fun _ => 1) (fun _ => (Real.sqrt 2 : ℂ))
    (fun _ => 1) (fun _ _ => 1)

noncomputable def step (g : QGate w) (b a : Bits w) : ℂ := factor g * g.mat b a

theorem istep (g : QGate w) (x y : Bits w) : Integral (step g x y) := by
  cases g with
  | H q => exact ihad q x y
  | T q => simpa [step, factor, QGate.mat] using it q x y
  | CNOT c t => simpa [step, factor, QGate.mat] using icx c t x y
  | rnand g => simpa [step, factor, QGate.mat] using iket (g.perm y) x

-- Prefixing one gate adds a factor of sqrt two precisely for a Hadamard.
noncomputable def scale (gs : List (QGate w)) : ℂ :=
  (Real.sqrt 2 : ℂ) ^ (gs.countP had)

theorem scale_cons (g : QGate w) (gs : List (QGate w)) :
    scale (g :: gs) = scale gs * factor g := by
  cases g <;> simp [scale, List.countP_cons, had, factor, pow_succ]

noncomputable def circuit : List (QGate w) → Op w
  | [] => 1
  | g :: gs => circuit gs * g.mat

theorem circuit_action (gs : List (QGate w)) (v : Amp w) :
    runQ gs v = (circuit gs).mulVec v := by
  induction gs generalizing v with
  | nil => simp [runQ, circuit]
  | cons g gs ih =>
    change runQ gs (g.mat.mulVec v) = _
    rw [ih, circuit, Matrix.mulVec_mulVec]

theorem column (gs : List (QGate w)) (x y : Bits w) :
    runQ gs (ket x) y = circuit gs y x := by
  simp [circuit_action, Matrix.mulVec, dotProduct, ket, mul_ite]

-- Fix the initial point and sum freely over the remaining path.
private lemma start {m : ℕ} (x : Bits w) (f : (Fin (m+1) → Bits w) → ℂ) :
    (∑ p, if p 0 = x then f p else 0) =
      ∑ p : Fin m → Bits w, f (Fin.cons x p) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bits w)),
    Fintype.sum_prod_type, Finset.sum_comm]
  simp

private noncomputable def pathWeight (C : List (QGate w)) (p : Fin (C.length + 1) → Bits w) : ℂ :=
  ∏ i : Fin C.length, step (C[i.val]'i.isLt) (p i.succ) (p i.castSucc)

private lemma weight_cons (g : QGate w) (C : List (QGate w)) (x : Bits w)
    (p : Fin (C.length + 1) → Bits w) :
    pathWeight (g :: C) (Fin.cons x p) = step g (p 0) x * pathWeight C p := by
  unfold pathWeight
  erw [Fin.prod_univ_succ (n := C.length)]
  simp [Fin.castSucc_succ]

private noncomputable def paths (C : List (QGate w)) (x y : Bits w) : ℂ :=
  ∑ p : Fin (C.length + 1) → Bits w,
    if p 0 = x then (if p (Fin.last C.length) = y then pathWeight C p else 0) else 0

private lemma nil_paths (x y : Bits w) : paths [] x y = (1 : Op w) y x := by
  unfold paths
  rw [start]
  simp [pathWeight, Matrix.one_apply, eq_comm]

-- The sum over the intermediate basis string collapses at the head of the tail path.
private lemma cons_paths (g : QGate w) (C : List (QGate w)) (x y : Bits w) :
    paths (g :: C) x y = ∑ z, paths C z y * step g z x := by
  unfold paths
  rw [start]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro p _
  simp only [List.length_cons, ← Fin.succ_last, Fin.cons_succ, weight_cons]
  simp [mul_comm]


theorem paths_integral (gs : List (QGate w)) (x y : Bits w) : Integral (paths gs x y) := by
  induction gs generalizing x with
  | nil =>
    rw [nil_paths, Matrix.one_apply]
    split <;> first | exact ione | exact izero
  | cons g gs ih =>
    rw [cons_paths]
    exact isum _ (fun z => (ih z).mul (istep g z x))

theorem scale_path (gs : List (QGate w)) (x y : Bits w) :
    scale gs * runQ gs (ket x) y = paths gs x y := by
  rw [column]
  induction gs generalizing x with
  | nil => simp [scale, circuit, nil_paths]
  | cons g gs ih =>
    rw [scale_cons, circuit, Matrix.mul_apply, Finset.mul_sum, cons_paths]
    apply Finset.sum_congr rfl
    intro z _
    rw [mul_mul_mul_comm, ih]
    rfl

-- The norm square has only the two real coordinates.
def Quadratic (r : ℝ) : Prop := ∃ a b : ℤ, r = (a : ℝ) + b * Real.sqrt 2

theorem norm_integral {z : ℂ} (hz : Integral z) : Quadratic (Complex.normSq z) := by
  obtain ⟨a, b, c, d, rfl⟩ := hz
  refine ⟨a^2+b^2+c^2+d^2, a*b-a*d+b*c+c*d, ?_⟩
  have angle : omega = (1 + Complex.I) * (Real.sqrt 2 : ℂ) / 2 := by
    rw [omega, div_eq_div_iff sqrt_ne (by norm_num)]
    rw [mul_assoc, ← pow_two, sqrt_sq]
  rw [pow_succ omega 2, phase_sq, angle, Complex.normSq_apply]
  simp
  ring_nf
  norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem sum_quadratic {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, Quadratic (f i)) :
    Quadratic (∑ i, f i) := by
  apply Finset.sum_induction
  · rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a+c, b+d, ?_⟩
    push_cast
    ring
  · exact ⟨0, 0, by simp⟩
  · exact fun i _ => hf i

theorem scale_probability (gs : List (QGate w)) (q : Fin w) (x : Bits w) :
    2 ^ (gs.countP had) * probOne q (runQ gs (ket x)) =
      ∑ y : Bits w, if y q = 1 then Complex.normSq (paths gs x y) else 0 := by
  rw [probOne, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← scale_path, Complex.normSq_mul, scale, map_pow, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp [mul_ite]

private noncomputable def contribution (gs : List (QGate w)) (x y : Bits w)
    (p : Fin (gs.length + 1) → Bits w) : ℂ :=
  if p 0 = x then (if p (Fin.last gs.length) = y then pathWeight gs p else 0) else 0

-- Both histories must end at the same measured basis string.
private theorem pair_endpoint (gs : List (QGate w)) (q : Fin w) (x : Bits w)
    (p r : Fin (gs.length + 1) → Bits w) :
    (∑ y : Bits w, if y q = 1 then contribution gs x y p * star (contribution gs x y r)
      else 0) =
      if p 0 = x ∧ r 0 = x ∧ p (Fin.last gs.length) = r (Fin.last gs.length) ∧
        p (Fin.last gs.length) q = 1 then pathWeight gs p * star (pathWeight gs r) else 0 := by
  rw [Finset.sum_eq_single (p (Fin.last gs.length))]
  · by_cases ha : p 0 = x
    · by_cases hb : r 0 = x
      · by_cases hc : p (Fin.last gs.length) = r (Fin.last gs.length)
        · simp [contribution, ha, hb, hc]
        · simp [contribution, ha, hb, hc, Ne.symm hc]
      · simp [contribution, hb]
    · simp [contribution, ha]
  · intro y _ h
    simp [contribution, Ne.symm h]
  · simp

private theorem pairs (gs : List (QGate w)) (q : Fin w) (x : Bits w) :
    ((∑ y : Bits w, if y q = 1 then Complex.normSq (paths gs x y) else 0 : ℝ) : ℂ) =
      ∑ p : Fin (gs.length + 1) → Bits w, ∑ r : Fin (gs.length + 1) → Bits w,
        if p 0 = x ∧ r 0 = x ∧ p (Fin.last gs.length) = r (Fin.last gs.length) ∧
          p (Fin.last gs.length) q = 1 then pathWeight gs p * star (pathWeight gs r) else 0 := by
  have expand (y : Bits w) :
      ((if y q = 1 then Complex.normSq (paths gs x y) else 0 : ℝ) : ℂ) =
        ∑ p, ∑ r, if y q = 1 then contribution gs x y p * star (contribution gs x y r)
          else 0 := by
    by_cases hy : y q = 1
    · simp only [ite_eq_left hy, ← Complex.mul_conj, ← Complex.star_def]
      change (∑ p, contribution gs x y p) * star (∑ r, contribution gs x y r) = _
      rw [star_sum, Finset.sum_mul_sum]
    · simp [hy]
  rw [Complex.ofReal_sum]
  simp_rw [expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun r _ => pair_endpoint gs q x p r)

end PEqualBQP.Outside.L_sim_30

open PEqualBQP PEqualBQP.UniformLanguages PEqualBQP.Outside.L_sim_30

theorem PEqualBQP.Outside.L_sim_30 :
    ∀ (w : ℕ) (gs : List (QGate w)) (q : Fin w) (x : Bits w),
      let h : ℕ := gs.countP (fun g => QGate.casesOn (motive := fun _ => Bool)
        g (fun _ => false) (fun _ => true) (fun _ => false) (fun _ _ => false))
      let stepW : QGate w → Bits w → Bits w → ℂ := fun g b a =>
        (QGate.casesOn (motive := fun _ => ℂ) g (fun _ => 1) (fun _ => (Real.sqrt 2 : ℂ))
          (fun _ => 1) (fun _ _ => 1)) * g.mat b a
      ((((2 : ℝ) ^ h * probOne q (runQ gs (ket x)) : ℝ) : ℂ) =
        ∑ p₁ : Fin (gs.length + 1) → Bits w, ∑ p₂ : Fin (gs.length + 1) → Bits w,
          if p₁ 0 = x ∧ p₂ 0 = x ∧ p₁ (Fin.last gs.length) = p₂ (Fin.last gs.length) ∧
              p₁ (Fin.last gs.length) q = 1 then
            (∏ i : Fin gs.length, stepW (gs[i.val]'i.isLt) (p₁ i.succ) (p₁ i.castSucc)) *
              star (∏ i : Fin gs.length, stepW (gs[i.val]'i.isLt) (p₂ i.succ) (p₂ i.castSucc))
          else 0) ∧
      (∃ a b : ℤ, (2 : ℝ) ^ h * probOne q (runQ gs (ket x)) = (a : ℝ) + b * Real.sqrt 2) := by
  intro w gs q x
  constructor
  · exact (congrArg Complex.ofReal (scale_probability gs q x)).trans (pairs gs q x)
  · change Quadratic (2 ^ (gs.countP had) * probOne q (runQ gs (ket x)))
    rw [scale_probability]
    apply sum_quadratic
    intro y
    split
    · exact norm_integral (paths_integral gs x y)
    · exact ⟨0, 0, by simp⟩
