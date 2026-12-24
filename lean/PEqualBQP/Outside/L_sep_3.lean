import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sep_3

variable {n : ℕ}

noncomputable def op (f : Bits n → Bool) : Option (Gate n) → Op n
  | some g => g.mat
  | none => phaseOracle f

noncomputable def run (f : Bits n → Bool) (C : OCircuit n) (v : Amp n) : Amp n :=
  C.foldl (fun w g => (op f g).mulVec w) v

theorem run_eq (f : Bits n → Bool) (C : OCircuit n) (v : Amp n) :
    (OCircuit.mat f C).mulVec v = run f C v := by
  have h (U : Op n) : (C.foldl (fun A g => op f g * A) U).mulVec v = run f C (U.mulVec v) := by
    induction C generalizing U with
    | nil => rfl
    | cons g C ih =>
      rw [List.foldl_cons,ih,← Matrix.mulVec_mulVec]
      rfl
  specialize h 1
  rw [Matrix.one_mulVec] at h
  exact h

-- A one-qubit row is supported on the two updates of that coordinate.
theorem row (q : Fin n) (x : Bits n) (v : Amp n) :
    (Gate.H q).mat.mulVec v x =
      ∑ b : Fin 2, matH (x q) b * v (Function.update x q b) := by
  let e : Fin 2 ↪ Bits n := ⟨fun b => Function.update x q b,by
    intro b c h
    simpa using congrFun h q⟩
  change (∑ y, onQubit q matH x y * v y) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (by
    intro y _ hy
    have off : ¬ ∀ j, j ≠ q → x j = y j := by
      intro h
      apply hy
      refine Finset.mem_map.mpr ⟨y q,Finset.mem_univ _,?_⟩
      funext j
      change Function.update x q (y q) j = y j
      by_cases hj : j = q
      · simp [hj]
      · rw [Function.update_of_ne hj,h j hj]
    simp [onQubit,off]),Finset.sum_map]
  apply Finset.sum_congr rfl
  intro b _
  have on : ∀ j, j ≠ q → x j = e b j :=
    fun _ hj => (Function.update_of_ne hj b x).symm
  have eq : e b q = b := Function.update_self ..
  simp only [onQubit,Matrix.of_apply,ite_eq_left on,eq]
  rfl

noncomputable def product (u : Fin n → Fin 2 → ℂ) : Amp n :=
  fun x => ∏ i, u i (x i)

theorem one (q : Fin n) (u v : Fin n → Fin 2 → ℂ)
    (same : ∀ j, j ≠ q → u j = v j)
    (h : ∀ b, (∑ c, matH b c * u q c) = v q b) :
    (Gate.H q).mat.mulVec (product u) = product v := by
  funext x
  let r := ∏ j ∈ Finset.univ.erase q, v j (x j)
  have split (c : Fin 2) : product u (Function.update x q c) = u q c * r := by
    unfold product
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q),Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have ne := (Finset.mem_erase.mp hj).1
    rw [same j ne,Function.update_of_ne ne]
  have last : product v x = v q (x q) * r :=
    (Finset.mul_prod_erase _ (fun i => v i (x i)) (Finset.mem_univ q)).symm
  rw [row,last]
  simp only [split,← mul_assoc,← Finset.sum_mul,h]

def layer (l : List (Fin n)) : OCircuit n := l.map (fun q => some (.H q))

-- In the running product only coordinates still in the list have yet
-- to be transformed. This includes the empty register.
theorem partial_layer (f : Bits n → Bool) (u v : Fin n → Fin 2 → ℂ)
    (h : ∀ i b, (∑ c, matH b c * u i c) = v i b)
    (l : List (Fin n)) (hl : l.Nodup) :
    run f (layer l) (product (fun i => if i ∈ l then u i else v i)) = product v := by
  induction l with
  | nil => simp [run,layer]
  | cons q l ih =>
    obtain ⟨hq,hl⟩ := List.nodup_cons.mp hl
    let before := fun i => if i ∈ q::l then u i else v i
    let after := fun i => if i ∈ l then u i else v i
    change run f (layer l) ((Gate.H q).mat.mulVec (product before)) = product v
    rw [one q before after (by intro j hj; simp [before,after,hj])
      (by intro b; simpa [before,after,hq] using h q b)]
    exact ih hl

theorem all_layer (f : Bits n → Bool) (u v : Fin n → Fin 2 → ℂ)
    (h : ∀ i b, (∑ c, matH b c * u i c) = v i b) :
    run f (layer (List.finRange n)) (product u) = product v := by
  simpa only [List.mem_finRange,ite_true] using
    partial_layer f u v h (List.finRange n) (List.nodup_finRange n)


def basis (s : Bits n) (q : Fin n) (b : Fin 2) : ℂ := if b = s q then 1 else 0

noncomputable def waves (s : Bits n) (q : Fin n) (b : Fin 2) : ℂ := matH b (s q)

theorem basis_eq (s : Bits n) : product (basis s) = ket s := by
  funext x
  by_cases h : x = s
  · simp [product,basis,ket,h]
  · rw [ket,ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem first (f : Bits n → Bool) :
    run f (layer (List.finRange n)) (ket0 n) = product (waves 0) := by
  change run f _ (ket (0 : Bits n)) = _
  rw [← basis_eq]
  apply all_layer
  intro i b
  simp [basis,waves,mul_ite]

theorem second (f : Bits n → Bool) (s : Bits n) :
    run f (layer (List.finRange n)) (product (waves s)) = ket s := by
  rw [← basis_eq]
  apply all_layer
  intro i b
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  unfold waves basis
  generalize s i = a
  fin_cases a <;> fin_cases b <;>
    simp [matH,Fin.sum_univ_two] <;> field_simp <;> ring_nf <;> simp [hs]

theorem parity (m : ℕ) :
    (if decide (m % 2 = 1) then (-1 : ℂ) else 1) = (-1 : ℂ)^m := by
  have e : (-1 : ℂ)^m = (-1 : ℂ)^(m%2) := by
    conv => lhs; rw [← Nat.mod_add_div m 2,pow_add,pow_mul]
    norm_num
  rw [e]
  rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h | h <;> simp [h]

-- The oracle's sign factors into the individual signs in a column
-- of the Hadamard transform.
theorem query (s : Bits n) :
    (phaseOracle (dot s)).mulVec (product (waves 0)) = product (waves s) := by
  funext x
  have entry (a b : Fin 2) : (-1 : ℂ)^(a.val*b.val) * matH b 0 = matH b a := by
    fin_cases a <;> fin_cases b <;> norm_num [matH,neg_div]
  have diag : (phaseOracle (dot s)).mulVec (product (waves 0)) x =
      (if dot s x then -1 else 1) * product (waves (0 : Bits n)) x := by
    classical
    simp [phaseOracle,Matrix.mulVec,dotProduct,Matrix.diagonal_apply,ite_mul]
  rw [diag,dot,parity,← Finset.prod_pow_eq_pow_sum,product,product,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => entry (s i) (x i))

def circuit (n : ℕ) : OCircuit n :=
  layer (List.finRange n) ++ none :: layer (List.finRange n)

theorem single (n : ℕ) : OCircuit.queries (circuit n) = 1 := by
  have empty : (layer (List.finRange n)).count none = 0 :=
    List.count_eq_zero.mpr (by simp [layer])
  simp [OCircuit.queries,circuit,List.count_append,empty]

theorem result (s : Bits n) :
    (OCircuit.mat (dot s) (circuit n)).mulVec (ket0 n) = ket s := by
  rw [run_eq,circuit,run,List.foldl_append]
  change run (dot s) (none :: layer (List.finRange n))
    (run (dot s) (layer (List.finRange n)) (ket0 n)) = _
  rw [first]
  change run (dot s) (layer (List.finRange n))
    ((phaseOracle (dot s)).mulVec (product (waves 0))) = _
  rw [query,second]

end PEqualBQP.Outside.L_sep_3

theorem PEqualBQP.Outside.L_sep_3 : ∀ n : ℕ, ∃ C : PEqualBQP.OCircuit n, PEqualBQP.OCircuit.queries C = 1 ∧ ∀ s : PEqualBQP.Bits n, Complex.normSq (Matrix.mulVec (PEqualBQP.OCircuit.mat (PEqualBQP.dot s) C) (PEqualBQP.ket0 n) s) = 1 := by
  intro n
  refine ⟨PEqualBQP.Outside.L_sep_3.circuit n,PEqualBQP.Outside.L_sep_3.single n,fun s => ?_⟩
  rw [PEqualBQP.Outside.L_sep_3.result]
  simp [PEqualBQP.ket]
