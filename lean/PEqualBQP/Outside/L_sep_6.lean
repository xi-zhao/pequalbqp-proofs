import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sep_6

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

def circuit (n : ℕ) : OCircuit n :=
  layer (List.finRange n) ++ none :: layer (List.finRange n)

theorem single (n : ℕ) : OCircuit.queries (circuit n) = 1 := by
  have empty : (layer (List.finRange n)).count none = 0 :=
    List.count_eq_zero.mpr (by simp [layer])
  simp [OCircuit.queries,circuit,List.count_append,empty]

theorem transform (f : Bits n → Bool) (x : Bits n) :
    run f (layer (List.finRange n)) (ket x) = product (waves x) := by
  rw [← basis_eq]
  apply all_layer
  intro i b
  simp [basis,waves,mul_ite]

-- Both the zero row and the zero column are constant.
noncomputable def scale (n : ℕ) : ℂ := ((Real.sqrt 2 : ℂ)⁻¹)^n

theorem zero_edges (f : Bits n → Bool) (x : Bits n) :
    let M := OCircuit.mat f (layer (List.finRange n))
    M 0 x = scale n ∧ M.mulVec (ket0 n) x = scale n := by
  let M := OCircuit.mat f (layer (List.finRange n))
  have col : M.mulVec (ket x) 0 = M 0 x := by
    classical
    simp [Matrix.mulVec,dotProduct,ket,mul_ite]
  have r (b : Fin 2) : matH 0 b = (Real.sqrt 2 : ℂ)⁻¹ := by
    fin_cases b <;> simp [matH]
  have c (b : Fin 2) : matH b 0 = (Real.sqrt 2 : ℂ)⁻¹ := by
    fin_cases b <;> simp [matH]
  change M 0 x = scale n ∧ M.mulVec (ket 0) x = scale n
  rw [← col]
  simp [M,run_eq,transform,product,waves,r,c,scale]

theorem sign_sum (f : Bits n → Bool) :
    (∑ x, if f x then (-1 : ℂ) else 1) =
      (2:ℂ)^n - 2 * ((Finset.univ.filter (fun x => f x = true)).card : ℂ) := by
  have e (x) : (if f x then (-1 : ℂ) else 1) = 1 - (if f x then (2:ℂ) else 0) := by
    cases f x <;> norm_num
  simp_rw [e]
  rw [Finset.sum_sub_distrib,← Finset.sum_filter]
  simp [Bits,mul_comm]

theorem scale_sq (n : ℕ) : scale n ^ 2 = ((2:ℂ)^n)⁻¹ := by
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [scale,← pow_mul,mul_comm,pow_mul,inv_pow,h,inv_pow]

/-- The return amplitude is the mean oracle sign, in every dimension including n = 0. -/
theorem return_amplitude (f : Bits n → Bool) :
    (OCircuit.mat f (circuit n)).mulVec (ket0 n) 0 =
      1 - 2 * ((Finset.univ.filter (fun x => f x = true)).card : ℂ) / (2:ℂ)^n := by
  let M := OCircuit.mat f (layer (List.finRange n))
  have row0 (x) : M 0 x = scale n := (zero_edges f x).1
  have phase (x) : (phaseOracle f).mulVec (M.mulVec (ket0 n)) x =
      (if f x then -1 else 1) * scale n := by
    have col0 : M.mulVec (ket0 n) x = scale n := (zero_edges f x).2
    have e (v : Amp n) : (phaseOracle f).mulVec v x = (if f x then -1 else 1) * v x := by
      classical
      simp [phaseOracle,Matrix.mulVec,dotProduct,Matrix.diagonal_apply,ite_mul]
    rw [e,col0]
  rw [run_eq,circuit,run,List.foldl_append]
  change run f (layer (List.finRange n))
    ((phaseOracle f).mulVec (run f (layer (List.finRange n)) (ket0 n))) 0 = _
  rw [← run_eq,← run_eq]
  change (∑ x, M 0 x * (phaseOracle f).mulVec (M.mulVec (ket0 n)) x) = _
  simp_rw [row0,phase]
  rw [← Finset.mul_sum,← Finset.sum_mul,sign_sum]
  let m : ℂ := (Finset.univ.filter (fun x => f x = true)).card
  calc
    _ = ((2:ℂ)^n - 2*m) * scale n ^ 2 := by unfold m; ring
    _ = _ := by rw [scale_sq,sub_mul,mul_inv_cancel₀ (by norm_num),div_eq_mul_inv]

theorem const_normSq (n : ℕ) (b : Bool) :
    Complex.normSq ((OCircuit.mat (fun _ => b) (circuit n)).mulVec (ket0 n) 0) = 1 := by
  rw [return_amplitude]
  cases b
  · rw [Finset.filter_false_of_mem]
    · simp
    · intro _ _
      simp
  · rw [Finset.filter_true_of_mem]
    · have hcard : ((Finset.univ : Finset (Bits n)).card : ℂ) = (2 : ℂ) ^ n := by
        simp [Bits]
      have hne : (2 : ℂ) ^ n ≠ 0 := by norm_num
      rw [hcard, div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hne]
      have hval : (1 : ℂ) - 2 * 1 = -1 := by norm_num
      rw [hval]
      simp
    · intro _ _
      rfl

theorem balanced_amplitude (n : ℕ) (f : Bits n → Bool)
    (hf : 2 * (Finset.univ.filter (fun x : Bits n => f x = true)).card = Fintype.card (Bits n)) :
    (OCircuit.mat f (circuit n)).mulVec (ket0 n) 0 = 0 := by
  rw [return_amplitude]
  have hcard : Fintype.card (Bits n) = 2 ^ n := by simp [Bits]
  have hnat : 2 * (Finset.univ.filter (fun x : Bits n => f x = true)).card = 2 ^ n :=
    hf.trans hcard
  have hcast : (2 : ℂ) * ((Finset.univ.filter (fun x : Bits n => f x = true)).card : ℂ) = (2 : ℂ) ^ n := by
    simpa using congrArg (fun k : ℕ => (k : ℂ)) hnat
  have hne : (2 : ℂ) ^ n ≠ 0 := by norm_num
  rw [hcast, div_eq_mul_inv, mul_inv_cancel₀ hne, sub_self]

end PEqualBQP.Outside.L_sep_6

theorem PEqualBQP.Outside.L_sep_6 :
    ∀ n : ℕ, ∃ C : PEqualBQP.OCircuit n, PEqualBQP.OCircuit.queries C = 1 ∧ (∀ b : Bool, Complex.normSq (Matrix.mulVec (PEqualBQP.OCircuit.mat (fun _ => b) C) (PEqualBQP.ket0 n) 0) = 1) ∧ ∀ f : PEqualBQP.Bits n → Bool, 2 * (Finset.univ.filter (fun x : PEqualBQP.Bits n => f x = true)).card = Fintype.card (PEqualBQP.Bits n) → Matrix.mulVec (PEqualBQP.OCircuit.mat f C) (PEqualBQP.ket0 n) 0 = 0 := by
  intro n
  exact ⟨PEqualBQP.Outside.L_sep_6.circuit n,
    PEqualBQP.Outside.L_sep_6.single n,
    PEqualBQP.Outside.L_sep_6.const_normSq n,
    PEqualBQP.Outside.L_sep_6.balanced_amplitude n⟩
