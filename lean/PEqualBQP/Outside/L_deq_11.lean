import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_deq_11
variable {n : ℕ}

theorem wire (q : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.conjTranspose (onQubit q U) = onQubit q (Matrix.conjTranspose U) := by
  ext x y
  have flip : (∀ j, j ≠ q → y j = x j) ↔ (∀ j, j ≠ q → x j = y j) :=
    ⟨fun h j hj => (h j hj).symm,fun h j hj => (h j hj).symm⟩
  simp only [Matrix.conjTranspose_apply,onQubit,Matrix.of_apply,flip]
  split <;> simp

theorem ctrl (c t : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.conjTranspose (controlled c t U) = controlled c t (Matrix.conjTranspose U) := by
  ext x y
  by_cases ct : c = t
  · by_cases h : x = y <;> simp [controlled,ct,h,eq_comm]
  have flip : (∀ j, j ≠ t → y j = x j) ↔ (∀ j, j ≠ t → x j = y j) :=
    ⟨fun h j hj => (h j hj).symm,fun h j hj => (h j hj).symm⟩
  by_cases h : ∀ j, j ≠ t → x j = y j
  · simp only [Matrix.conjTranspose_apply,controlled,Matrix.of_apply,ite_eq_right ct,
      ite_eq_left (flip.mpr h),ite_eq_left h,h c ct]
    by_cases hz : y c = 0 <;> by_cases e : x = y <;> simp [hz,e,eq_comm]
  · have ne : x ≠ y := fun e => h (fun j _ => congrFun e j)
    simp [controlled,ct,flip,h,ne,Ne.symm ne]

def adj (g : Gate n) : Gate n :=
  match g with
  | .S q => .Sdg q
  | .Sdg q => .S q
  | .T q => .Tdg q
  | .Tdg q => .T q
  | g' => g'

theorem gate_adj (g : Gate n) : (adj g).mat = Matrix.conjTranspose g.mat := by
  cases g <;> simp only [adj,Gate.mat,wire,ctrl] <;> congr 1 <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [matH,matS,matSdg,matT,matTdg,matX,matZ]

theorem append_mat (D C : Circuit n) : Circuit.mat (D ++ C) = C.mat * D.mat := by
  let step := fun (U : Op n) (g : Gate n) => g.mat * U
  have fold (A : Op n) : C.foldl step (A * D.mat) = C.foldl step A * D.mat := by
    induction C generalizing A with
    | nil => rfl
    | cons g C ih =>
      simp only [List.foldl_cons,step,← Matrix.mul_assoc]
      exact ih (g.mat * A)
  rw [Circuit.mat,List.foldl_append]
  simpa only [one_mul,step,Circuit.mat] using fold 1

theorem circuit_adj (C : Circuit n) :
    Circuit.mat (C.reverse.map adj) = Matrix.conjTranspose C.mat := by
  induction C with
  | nil => simp [Circuit.mat]
  | cons g C ih =>
    have cons : Circuit.mat (g :: C) = Circuit.mat C * g.mat := by
      simpa [Circuit.mat] using append_mat [g] C
    rw [List.reverse_cons,List.map_append,append_mat,ih,cons,Matrix.conjTranspose_mul]
    simp [Circuit.mat,gate_adj]

open scoped Kronecker

theorem local_unitary (q : Fin n) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : U ∈ unitary _) : onQubit q U ∈ unitary (Op n) := by
  let e := Equiv.funSplitAt q (Fin 2)
  let I : Matrix ({j // j ≠ q} → Fin 2) ({j // j ≠ q} → Fin 2) ℂ := 1
  have rep : onQubit q U = (U ⊗ₖ I).submatrix e e := by
    ext x y
    have rest : (fun j : {j // j ≠ q} => x j.val) = (fun j : {j // j ≠ q} => y j.val) ↔
        ∀ j, j ≠ q → x j = y j :=
      ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩
    simp [onQubit,e,I,Matrix.kroneckerMap_apply,Matrix.one_apply,rest,mul_ite]
  rw [rep,Matrix.submatrix_equiv_mem_unitary]
  exact Matrix.kronecker_mem_unitary hu (one_mem _)

theorem cz_unitary (c t : Fin n) : (Gate.CZ c t).mat ∈ unitary (Op n) := by
  let d : Bits n → ℂ := fun x =>
    if c = t then 1 else if x c = 0 then 1 else if x t = 0 then 1 else -1
  have entry (i j : Fin 2) : matZ i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
    fin_cases i <;> fin_cases j <;> rfl
  have diag : (Gate.CZ c t).mat = Matrix.diagonal d := by
    ext x y
    by_cases eq : x = y
    · subst y
      simp [Gate.mat,controlled,d,entry]
    · have off : (∀ j, j ≠ t → x j = y j) → x t ≠ y t := by
        intro same ht
        apply eq
        funext j
        by_cases jt : j = t
        · exact jt.symm ▸ ht
        · exact same j jt
      by_cases hs : ∀ j, j ≠ t → x j = y j
      · simp [Gate.mat,controlled,eq,entry,off hs]
      · simp [Gate.mat,controlled,eq,hs]
  rw [diag,Matrix.diagonal_mem_unitary,Pi.mem_unitary_iff]
  intro x
  unfold d
  split_ifs <;> simp [Unitary.mem_iff]

theorem gate_unitary (g : Gate n) : g.mat ∈ unitary (Op n) := by
  cases g with
  | H q => exact UniformLanguages.QGate.mat_unitary (.H q)
  | T q => exact UniformLanguages.QGate.mat_unitary (.T q)
  | Tdg q =>
    change (adj (.T q)).mat ∈ _
    rw [gate_adj,← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem (UniformLanguages.QGate.mat_unitary (.T q))
  | CNOT c t => exact UniformLanguages.QGate.mat_unitary (.CNOT c t)
  | CZ c t => exact cz_unitary c t
  | S q | Sdg q | X q | Z q =>
    rw [Gate.mat]
    apply local_unitary
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matS,matSdg,matX,matZ,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.star_eq_conjTranspose]

theorem circuit_unitary (C : Circuit n) : C.mat ∈ unitary (Op n) := by
  induction C with
  | nil => exact one_mem _
  | cons g C ih =>
    have h : Circuit.mat (g :: C) = Circuit.mat C * g.mat := by
      simpa [Circuit.mat] using append_mat [g] C
    rw [h]
    exact mul_mem ih (gate_unitary g)

theorem inverse_clifford (C : Circuit n) (hc : C.IsClifford) :
    Circuit.IsClifford (C.reverse.map adj) := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  have e : (adj a).isT = a.isT := by cases a <;> rfl
  exact e.trans (hc a (List.mem_reverse.mp ha))

theorem clifford_count (C : Circuit n) (hc : C.IsClifford) : C.tCount = 0 := by
  apply List.countP_eq_zero.mpr
  intro g hg
  simp [hc g hg]

theorem frame (A B C : Circuit n) (ha : A.IsClifford) (hb : B.IsClifford) :
    ∃ D : Circuit n, D.mat = B.mat * C.mat * A.mat ∧ D.tCount = C.tCount := by
  refine ⟨A ++ C ++ B,?_,?_⟩
  · rw [append_mat,append_mat,Matrix.mul_assoc]
  · change (A ++ C ++ B).countP Gate.isT = _
    rw [List.countP_append,List.countP_append]
    change A.tCount + C.tCount + B.tCount = C.tCount
    rw [clifford_count A ha,clifford_count B hb,zero_add,add_zero]

/-- The construction preserves the exact number of T and T† gates.
    Thus either an exact count or a budget may be used as the predicate. -/
theorem invariant (U : Op n) (A B : Circuit n) (ha : A.IsClifford) (hb : B.IsClifford)
    (p : ℕ → Prop) :
    (∃ C : Circuit n, C.mat = U ∧ p C.tCount) ↔
      ∃ C : Circuit n, C.mat = B.mat * U * A.mat ∧ p C.tCount := by
  constructor
  · rintro ⟨C,h,e⟩
    obtain ⟨D,m,c⟩ := frame A B C ha hb
    exact ⟨D,by rw [m,h],by rw [c]; exact e⟩
  · rintro ⟨C,h,e⟩
    obtain ⟨D,m,c⟩ := frame _ _ C (inverse_clifford A ha) (inverse_clifford B hb)
    refine ⟨D,?_,by rw [c]; exact e⟩
    rw [m,h,circuit_adj,circuit_adj,← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose,← Matrix.mul_assoc,← Matrix.mul_assoc,
      (Unitary.mem_iff.mp (circuit_unitary B)).1,one_mul,Matrix.mul_assoc,
      (Unitary.mem_iff.mp (circuit_unitary A)).2,mul_one]

end PEqualBQP.Outside.L_deq_11

theorem PEqualBQP.Outside.L_deq_11 : ∀ (n k : ℕ) (U : PEqualBQP.Op n) (A B : PEqualBQP.Circuit n), PEqualBQP.Circuit.IsClifford A → PEqualBQP.Circuit.IsClifford B → ((∃ C : PEqualBQP.Circuit n, PEqualBQP.Circuit.mat C = U ∧ PEqualBQP.Circuit.tCount C ≤ k) ↔ (∃ C : PEqualBQP.Circuit n, PEqualBQP.Circuit.mat C = PEqualBQP.Circuit.mat B * U * PEqualBQP.Circuit.mat A ∧ PEqualBQP.Circuit.tCount C ≤ k)) := by
  intro n k U A B ha hb
  exact PEqualBQP.Outside.L_deq_11.invariant U A B ha hb (fun t => t ≤ k)
