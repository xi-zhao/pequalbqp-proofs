import Mathlib.Tactic.FinCases
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sim_33
variable {n m N : ℕ}

-- Adapted from pequalbqp-proofs L_sim_8.lean (Apache-2.0).
-- We keep the wire partition and its stabilizer closure, and extend
-- the tensor decomposition to track the precise coefficient cost.

-- A partition of the wires, with a change of index for sums over basis strings.
structure Split (n m N : ℕ) where
  left : Fin n → Fin N
  right : Fin m → Fin N
  il : Function.Injective left
  ir : Function.Injective right
  disjoint : ∀ i j, left i ≠ right j
  cover : ∀ k, (∃ i, k = left i) ∨ (∃ j, k = right j)
  split : Bits N ≃ Bits n × Bits m
  spec : ∀ x, split x = (x ∘ left, x ∘ right)

def blocks (n m : ℕ) : Split n m (n+m) where
  left := Fin.castAdd m
  right := Fin.natAdd n
  il := Fin.castAdd_injective n m
  ir := Fin.natAdd_injective m n
  disjoint := by
    intro i j h
    have := congrArg Fin.val h
    change i.val = n + j.val at this
    omega
  cover := by
    intro k
    induction k using Fin.addCases with
    | left i => exact Or.inl ⟨i,rfl⟩
    | right j => exact Or.inr ⟨j,rfl⟩
  split := (Fin.appendEquiv n m).symm
  spec := fun _ => rfl

def Split.swap (p : Split n m N) : Split m n N where
  left := p.right
  right := p.left
  il := p.ir
  ir := p.il
  disjoint := fun i j => (p.disjoint j i).symm
  cover := fun k => (p.cover k).symm
  split := p.split.trans (Equiv.prodComm _ _)
  spec := by intro x; rw [Equiv.trans_apply,p.spec]; rfl

theorem same (p : Split n m N) (x y : Bits N) :
    x = y ↔ x ∘ p.left = y ∘ p.left ∧ x ∘ p.right = y ∘ p.right := by
  rw [← p.split.injective.eq_iff,p.spec,p.spec,Prod.mk.injEq]

theorem except (p : Split n m N) (x y : Bits N) (q : Fin n) :
    (∀ k, k ≠ p.left q → x k = y k) ↔
    (∀ i, i ≠ q → x (p.left i) = y (p.left i)) ∧ x ∘ p.right = y ∘ p.right := by
  constructor
  · intro h
    exact ⟨fun i hi => h _ (p.il.ne hi),funext (fun j => h _ (p.disjoint q j).symm)⟩
  · rintro ⟨hl,hr⟩ k hk
    rcases p.cover k with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact hl i (fun e => hk (congrArg _ e))
    · exact congrFun hr j

def place (e : Fin n → Fin N) : Gate n → Gate N
  | .H q => .H (e q)
  | .S q => .S (e q)
  | .Sdg q => .Sdg (e q)
  | .T q => .T (e q)
  | .Tdg q => .Tdg (e q)
  | .X q => .X (e q)
  | .Z q => .Z (e q)
  | .CNOT c t => .CNOT (e c) (e t)
  | .CZ c t => .CZ (e c) (e t)

theorem clifford (e : Fin n → Fin N) (C : Circuit n) (h : C.IsClifford) :
    Circuit.IsClifford (C.map (place e)) := by
  intro a ha
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
  have hT : (place e g).isT = g.isT := by cases g <;> rfl
  exact hT.trans (h g hg)

-- A gate on the first block has zero entries between different second blocks.
theorem entry (p : Split n m N) (g : Gate n) (x y : Bits N) :
    (place p.left g).mat x y =
      if x ∘ p.right = y ∘ p.right then g.mat (x ∘ p.left) (y ∘ p.left) else 0 := by
  cases g <;>
    simp only [place,Gate.mat,onQubit,controlled,Matrix.of_apply,Function.comp_apply,
      except p x y,same p x y,p.il.eq_iff] <;>
    by_cases h : x ∘ p.right = y ∘ p.right <;> simp [h]

def tensor (p : Split n m N) (u : Amp n) (v : Amp m) : Amp N :=
  fun x => u (x ∘ p.left) * v (x ∘ p.right)

theorem gate_tensor (p : Split n m N) (g : Gate n) (u : Amp n) (v : Amp m) :
    (place p.left g).mat.mulVec (tensor p u v) = tensor p (g.mat.mulVec u) v := by
  funext x
  let f := fun y : Bits n × Bits m =>
    if x ∘ p.right = y.2 then g.mat (x ∘ p.left) y.1 * (u y.1 * v y.2) else 0
  change (∑ y, (place p.left g).mat x y * tensor p u v y) =
    (∑ a, g.mat (x ∘ p.left) a * u a) * v (x ∘ p.right)
  calc
    _ = ∑ y, f y := by
      apply Fintype.sum_equiv p.split
      intro y
      simp only [entry,p.spec,tensor,f,ite_mul,zero_mul]
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      simp only [f,Fintype.sum_ite_eq,mul_assoc]

noncomputable def run (C : Circuit n) (v : Amp n) : Amp n :=
  C.foldl (fun w g => g.mat.mulVec w) v

theorem run_append (C D : Circuit n) (v : Amp n) :
    run (C ++ D) v = run D (run C v) := List.foldl_append

theorem output (C : Circuit n) : C.out = run C (ket0 n) := by
  have fold (U : Op n) :
      (C.foldl (fun A g => g.mat * A) U).mulVec (ket0 n) = run C (U.mulVec (ket0 n)) := by
    induction C generalizing U with
    | nil => rfl
    | cons g C ih =>
      rw [List.foldl_cons,ih,← Matrix.mulVec_mulVec]
      rfl
  simpa only [Circuit.out,Circuit.mat,Matrix.one_mulVec] using fold 1

theorem run_tensor (p : Split n m N) (C : Circuit n) (u : Amp n) (v : Amp m) :
    run (C.map (place p.left)) (tensor p u v) = tensor p (run C u) v := by
  induction C generalizing u with
  | nil => rfl
  | cons g C ih =>
    change run (C.map (place p.left)) ((place p.left g).mat.mulVec (tensor p u v)) =
      tensor p (run C (g.mat.mulVec u)) v
    rw [gate_tensor,ih]

theorem zero_tensor (p : Split n m N) : ket0 N = tensor p (ket0 n) (ket0 m) := by
  funext x
  have eq : x = 0 ↔ x ∘ p.left = 0 ∧ x ∘ p.right = 0 := same p x 0
  unfold tensor ket0
  simp only [eq]
  split_ifs <;> simp_all

theorem swap_tensor (p : Split n m N) (u : Amp n) (v : Amp m) :
    tensor p u v = tensor p.swap v u := by
  funext x
  exact mul_comm _ _

theorem stabilizer (p : Split n m N) (u : Amp n) (v : Amp m)
    (hu : IsStabilizerState u) (hv : IsStabilizerState v) :
    IsStabilizerState (tensor p u v) := by
  obtain ⟨C,hC,rfl⟩ := hu
  obtain ⟨D,hD,rfl⟩ := hv
  refine ⟨C.map (place p.left) ++ D.map (place p.right),?_,?_⟩
  · intro g hg
    exact (List.mem_append.mp hg).elim (clifford _ C hC g) (clifford _ D hD g)
  · rw [output,output,output,zero_tensor p,run_append,run_tensor,
      swap_tensor p _ (ket0 m),swap_tensor p _ (run D _)]
    exact (run_tensor p.swap D _ _).symm

def Decomp (u : Amp n) (a : ℕ) (r : ℝ) : Prop :=
  ∃ (c : Fin a → ℂ) (φ : Fin a → Amp n), (∀ j, IsStabilizerState (φ j)) ∧
    u = ∑ j, c j • φ j ∧ (∑ j, Real.sqrt (Complex.normSq (c j))) ^ 2 = r

theorem product (p : Split n m N) {a b : ℕ} {u : Amp n} {v : Amp m} {r s : ℝ}
    (hu : Decomp u a r) (hv : Decomp v b s) :
    Decomp (tensor p u v) (a*b) (r*s) := by
  obtain ⟨c,f,hf,rfl,rfl⟩ := hu
  obtain ⟨d,g,hg,rfl,rfl⟩ := hv
  let E : Fin (a*b) ≃ Fin a × Fin b := finProdFinEquiv.symm
  refine ⟨fun k => c (E k).1 * d (E k).2,fun k => tensor p (f (E k).1) (g (E k).2),
    fun k => stabilizer p _ _ (hf _) (hg _),?_,?_⟩
  · funext x
    simp only [tensor,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_mul_sum,← Fintype.sum_prod_type' (fun i j =>
      c i * f i (x ∘ p.left) * (d j * g j (x ∘ p.right)))]
    symm
    apply Fintype.sum_equiv E
    intro k
    exact mul_mul_mul_comm _ _ _ _
  · rw [← mul_pow]
    congr 1
    rw [Finset.sum_mul_sum,← Fintype.sum_prod_type' (fun i j =>
      Real.sqrt (Complex.normSq (c i)) * Real.sqrt (Complex.normSq (d j)))]
    apply Fintype.sum_equiv E
    intro k
    rw [map_mul, Real.sqrt_mul (Complex.normSq_nonneg _)]

theorem magicTensor (n : ℕ) :
    magicT (n+1) = tensor (blocks n 1) (magicT n) (magicT 1) := by
  funext x
  have hw : weight x = weight (x ∘ (blocks n 1).left) +
      weight (x ∘ (blocks n 1).right) := Fin.sum_univ_add _
  simp only [tensor,magicT,hw,pow_add,div_mul_div_comm]

theorem empty : Decomp (magicT 0) 1 1 := by
  refine ⟨fun _ => 1, fun _ => ket0 0, fun _ => ⟨[], by simp [Circuit.IsClifford], ?_⟩, ?_, ?_⟩
  · simp [Circuit.out, Circuit.mat]
  · rw [Fintype.sum_unique, one_smul]
    funext x
    simp [magicT, weight, ket0, Subsingleton.elim x 0]
  · simp

open Complex

noncomputable def coeff : ℂ := (1 + I * ((Real.sqrt 2 : ℂ) - 1)) / 2

private lemma csum : coeff + star coeff = 1 := by
  simp only [coeff, star_def, map_div₀, map_add, map_one, map_mul, conj_I,
    map_sub, conj_ofReal, map_ofNat]
  ring

private lemma cphase : coeff + star coeff * I = omega := by
  have hr : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  rw [omega, eq_div_iff hn]
  simp only [coeff, star_def, map_div₀, map_add, map_one, map_mul, conj_I,
    map_sub, conj_ofReal, map_ofNat]
  linear_combination (1+I)/2 * hr - (Real.sqrt 2 : ℂ)*((Real.sqrt 2 : ℂ)-1)/2 * I_sq

private lemma cost :
    (Real.sqrt (normSq coeff) + Real.sqrt (normSq (star coeff))) ^ 2 =
      4 - 2 * Real.sqrt 2 := by
  rw [star_def, normSq_conj, ← two_mul, mul_pow, Real.sq_sqrt (normSq_nonneg _)]
  simp [coeff, normSq_apply]
  linear_combination Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

private lemma row (U : Op 1) (v : Amp 1) (x : Bits 1) :
    U.mulVec v x = U x 0 * v 0 + U x 1 * v 1 := by
  let e : Fin 2 ≃ Bits 1 := ⟨fun b _ => b, fun x => x 0, fun _ => rfl,
    fun x => funext (fun i => congrArg x (Subsingleton.elim 0 i))⟩
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Fin.sum_univ_two]
  rfl

theorem single : Decomp (magicT 1) 2 (4 - 2 * Real.sqrt 2) := by
  let u : Circuit 1 := [.H 0]
  let v : Circuit 1 := [.H 0,.S 0]
  refine ⟨![coeff, star coeff], ![u.out, v.out], ?_, ?_, ?_⟩
  · exact Fin.forall_fin_two.mpr ⟨⟨u, by simp [u,Circuit.IsClifford,Gate.isT], rfl⟩,
      ⟨v, by simp [v,Circuit.IsClifford,Gate.isT], rfl⟩⟩
  · rw [Fin.sum_univ_two]
    change magicT 1 = coeff • u.out + star coeff • v.out
    funext x
    have off : (1 : Bits 1) ≠ 0 := by decide
    simp only [u,v,Circuit.out,Circuit.mat,List.foldl_cons,List.foldl_nil,mul_one,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,← Matrix.mulVec_mulVec,row,
      ket0,off,ite_true,ite_false,mul_zero,add_zero,
      Gate.mat,onQubit,Matrix.of_apply, Subsingleton.elim (α := Fin 1) _ (0 : Fin 1),
      ne_eq,not_true_eq_false,IsEmpty.forall_iff,implies_true,Pi.zero_apply,Pi.one_apply,
      magicT,weight,Fin.sum_univ_one,pow_one]
    generalize x 0 = b
    fin_cases b <;> simp [matH,matS] <;> rw [← star_def]
    · linear_combination -(Real.sqrt 2 : ℂ)⁻¹ * csum
    · linear_combination -(Real.sqrt 2 : ℂ)⁻¹ * cphase
  · rw [Fin.sum_univ_two]
    exact cost

end PEqualBQP.Outside.L_sim_33

open PEqualBQP PEqualBQP.Outside.L_sim_33

theorem PEqualBQP.Outside.L_sim_33 :
    ∀ n : ℕ, ∃ (c : Fin (2 ^ n) → ℂ) (φ : Fin (2 ^ n) → PEqualBQP.Amp n),
      (∀ j, PEqualBQP.IsStabilizerState (φ j)) ∧ PEqualBQP.magicT n = ∑ j, c j • φ j ∧
        (∑ j, Real.sqrt (Complex.normSq (c j))) ^ 2 = (4 - 2 * Real.sqrt 2) ^ n := by
  intro n
  change Decomp (magicT n) (2 ^ n) ((4 - 2 * Real.sqrt 2) ^ n)
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact empty
  | succ n ih =>
    rw [pow_succ, pow_succ, magicTensor]
    exact product (blocks n 1) ih single
