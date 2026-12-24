import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sim_8
variable {n m N : ℕ}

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

-- Use the product of the two index sets, including either empty decomposition.
theorem rank (p : Split n m N) (a b : ℕ) (u : Amp n) (v : Amp m)
    (hu : StabRankLE u a) (hv : StabRankLE v b) :
    StabRankLE (tensor p u v) (a*b) := by
  obtain ⟨c,s,hs,rfl⟩ := hu
  obtain ⟨d,t,ht,rfl⟩ := hv
  let E : Fin (a*b) ≃ Fin a × Fin b := finProdFinEquiv.symm
  refine ⟨fun k => c (E k).1 * d (E k).2,fun k => tensor p (s (E k).1) (t (E k).2),
    fun k => stabilizer p _ _ (hs _) (ht _),?_⟩
  funext x
  simp only [tensor,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_mul_sum,← Fintype.sum_prod_type' (fun i j =>
    c i * s i (x ∘ p.left) * (d j * t j (x ∘ p.right)))]
  symm
  apply Fintype.sum_equiv E
  intro k
  exact mul_mul_mul_comm _ _ _ _

end PEqualBQP.Outside.L_sim_8

theorem PEqualBQP.Outside.L_sim_8 : ∀ (n m a b : ℕ) (u : PEqualBQP.Amp n) (v : PEqualBQP.Amp m), PEqualBQP.StabRankLE u a → PEqualBQP.StabRankLE v b → PEqualBQP.StabRankLE (fun x : PEqualBQP.Bits (n + m) => u (fun i => x (Fin.castAdd m i)) * v (fun j => x (Fin.natAdd n j))) (a * b) := by
  intro n m a b u v hu hv
  exact PEqualBQP.Outside.L_sim_8.rank (PEqualBQP.Outside.L_sim_8.blocks n m) a b u v hu hv
