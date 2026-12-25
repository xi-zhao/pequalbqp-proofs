import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sep_8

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

theorem transform (f : Bits n → Bool) (x : Bits n) :
    run f (layer (List.finRange n)) (ket x) = product (waves x) := by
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

noncomputable def scale (n : ℕ) : ℂ := ((Real.sqrt 2 : ℂ)⁻¹)^n

theorem scale_sq (n : ℕ) : scale n ^ 2 = ((2:ℂ)^n)⁻¹ := by
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [scale,← pow_mul,mul_comm,pow_mul,inv_pow,h,inv_pow]

theorem omega4 : omega ^ 4 = -1 := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h : omega^2 = Complex.I := by
    rw [omega, div_pow, hs]
    apply (div_eq_iff (by norm_num : (2:ℂ) ≠ 0)).2
    linear_combination Complex.I_sq
  rw [show 4 = 2 * 2 from rfl, pow_mul, h, Complex.I_sq]

theorem column (M : Op n) (x y : Bits n) :
    M.mulVec (ket x) y = M y x := by
  classical
  simp [Matrix.mulVec, dotProduct, ket, mul_ite]

theorem agree (x y : Bits n) (t : Fin n) (b : Fin 2) :
    y = Function.update x t b ↔ (∀ i, i ≠ t → y i = x i) ∧ y t = b := by
  constructor
  · rintro rfl
    exact ⟨fun i hi => Function.update_of_ne hi .., by simp⟩
  · rintro ⟨h,hb⟩
    funext i
    by_cases hi : i = t <;> simp [hi,hb,h]

theorem t_ket (t : Fin n) (x : Bits n) :
    (Gate.T t).mat.mulVec (ket x) = (omega ^ (x t).val) • ket x := by
  funext y
  rw [column]
  have eq : y = x ↔ (∀ i, i ≠ t → y i = x i) ∧ y t = x t := by
    simpa using agree x y t (x t)
  have diag : ∀ i j : Fin 2, matT i j = if i = j then omega ^ j.val else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [matT]
  simp [Gate.mat,onQubit,ket,diag,eq,ite_and,mul_ite]

def flipAt (c t : Fin n) (x : Bits n) : Bits n := Function.update x t (x c + x t)

theorem cx_ket (c t : Fin n) (h : c ≠ t) (x : Bits n) :
    (Gate.CNOT c t).mat.mulVec (ket x) = ket (flipAt c t x) := by
  funext y
  rw [column]
  have eq : y = x ↔ (∀ i, i ≠ t → y i = x i) ∧ y t = x t := by
    simpa using agree x y t (x t)
  have bit : ∀ i j : Fin 2, matX i j = if i = 1 + j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  by_cases off : ∀ i, i ≠ t → y i = x i
  · by_cases hc : x c = 0
    · simp [Gate.mat,controlled,ket,flipAt,eq,h,off,hc]
    · have one : x c = 1 := (by decide : ∀ d : Fin 2, d ≠ 0 → d = 1) _ hc
      simp [Gate.mat,controlled,ket,flipAt,agree,h,off,one,bit,ite_and]
  · simp [Gate.mat,controlled,ket,flipAt,agree,eq,h,off]

theorem append (f : Bits n → Bool) (C D : OCircuit n) (v : Amp n) :
    run f (C ++ D) v = run f D (run f C v) := by simp only [run,List.foldl_append]

theorem linear (f : Bits n → Bool) (C : OCircuit n) (z : ℂ) (v : Amp n) :
    run f C (z • v) = z • run f C v := by
  rw [← run_eq,← run_eq,Matrix.mulVec_smul]

theorem plus (f : Bits n → Bool) (C : OCircuit n) (u v : Amp n) :
    run f C (u + v) = run f C u + run f C v := by
  rw [← run_eq,← run_eq,← run_eq,Matrix.mulVec_add]

theorem minus (f : Bits n → Bool) (C : OCircuit n) (u v : Amp n) :
    run f C (u - v) = run f C u - run f C v := by
  rw [← run_eq,← run_eq,← run_eq,Matrix.mulVec_sub]

def Powers (f : Bits 3 → Bool) (p : OCircuit 3) (x : Bits 3) (k : ℕ) : Prop :=
  run f p (ket x) = omega ^ k • ket x

variable {f : Bits 3 → Bool} {x : Bits 3}

theorem Powers.join {p q : OCircuit 3} {a b : ℕ}
    (hp : Powers f p x a) (hq : Powers f q x b) : Powers f (p ++ q) x (a+b) := by
  unfold Powers at *
  rw [append,hp,linear,hq,smul_smul,pow_add]

def phase (t : Fin 3) : OCircuit 3 := [some (.T t)]

theorem phase_run (f : Bits 3 → Bool) (x : Bits 3) (t : Fin 3) :
    Powers f (phase t) x (x t).val := t_ket t x

-- Temporarily compute a parity on wire t and restore the wire afterwards.
def parity (c t : Fin 3) (p : OCircuit 3) : OCircuit 3 :=
  [some (.CNOT c t)] ++ p ++ [some (.CNOT c t)]

theorem parity_run {p : OCircuit 3} {k : ℕ} {c t : Fin 3} (h : c ≠ t)
    (hp : Powers f p (flipAt c t x) k) : Powers f (parity c t p) x k := by
  have eq : flipAt c t (flipAt c t x) = x := by
    have can : ∀ a b : Fin 2, a + (a + b) = b := by decide
    simp [flipAt,h,can]
  have hc (v : Bits 3) : run f [some (.CNOT c t)] (ket v) = ket (flipAt c t v) :=
    cx_ket _ _ h v
  unfold Powers at *
  rw [parity,append,append,hc,hp,linear,hc,eq]

theorem pair_run (f : Bits 3 → Bool) (x : Bits 3) {c t : Fin 3} (h : c ≠ t) :
    Powers f (parity c t (phase t)) x (x c + x t).val := by
  apply parity_run h
  simpa only [flipAt,Function.update_self] using phase_run f (flipAt c t x) t

-- The seven nonempty parities contribute four T phases for each nonzero
-- bit string and none for 000. This implements 2|000⟩⟨000| - I exactly.
def reflect : OCircuit 3 :=
  phase 0 ++ phase 1 ++ phase 2 ++ parity 0 1 (phase 1) ++
  parity 0 2 (phase 2) ++ parity 1 2 (phase 2) ++ parity 1 2 (parity 0 2 (phase 2))

theorem reflect_ket (f : Bits 3 → Bool) (x : Bits 3) :
    run f reflect (ket x) = (if x = 0 then (1 : ℂ) else -1) • ket x := by
  have triple : Powers f (parity 1 2 (parity 0 2 (phase 2))) x
      (x 0 + (x 1 + x 2)).val := by
    apply parity_run (by decide)
    simpa only [flipAt,Function.update_self,Function.update_of_ne (by decide : (0:Fin 3) ≠ 2)]
      using pair_run f (flipAt 1 2 x) (by decide : (0:Fin 3) ≠ 2)
  have joined := ((((((phase_run f x 0).join (phase_run f x 1)).join (phase_run f x 2)).join
    (pair_run f x (by decide : (0:Fin 3) ≠ 1))).join
    (pair_run f x (by decide : (0:Fin 3) ≠ 2))).join
    (pair_run f x (by decide : (1:Fin 3) ≠ 2))).join triple
  have count : ∀ a b c : Fin 2, a.val+b.val+c.val+(a+b).val+(a+c).val+(b+c).val+
      (a+(b+c)).val = if a = 0 ∧ b = 0 ∧ c = 0 then 0 else 4 := by decide
  have zero : x = 0 ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨a,b,c⟩
      funext i
      fin_cases i
      · exact a
      · exact b
      · exact c
  unfold Powers at joined
  rw [reflect,joined,count]
  by_cases h : x = 0
  · rw [ite_eq_left (zero.mp h),ite_eq_left h,pow_zero]
  · rw [ite_eq_right (mt zero.mpr h),ite_eq_right h,omega4]

theorem reflect_run (f : Bits 3 → Bool) (v : Amp 3) :
    run f reflect v = (2 * v 0) • ket 0 - v := by
  have entry (a b : Bits 3) : OCircuit.mat f reflect a b =
      (if b = 0 then (1:ℂ) else -1) * ket b a := by
    rw [← column (OCircuit.mat f reflect) b a,run_eq,reflect_ket,Pi.smul_apply,smul_eq_mul]
  funext y
  rw [← run_eq,Matrix.mulVec,dotProduct,Finset.sum_eq_single y]
  · by_cases h : y = 0 <;> simp [entry,ket,h]
    ring
  · intro x _ hx
    simp [entry,ket,Ne.symm hx]
  · simp

def walsh : OCircuit 3 := layer (List.finRange 3)
def groverStep : OCircuit 3 := [none] ++ walsh ++ reflect ++ walsh
def circuit : OCircuit 3 := walsh ++ groverStep ++ groverStep

theorem two_queries : OCircuit.queries circuit = 2 := by decide

theorem wave_zero (x : Bits 3) :
    product (waves x) 0 = scale 3 ∧ product (waves (0 : Bits 3)) x = scale 3 := by
  have r (b : Fin 2) : matH 0 b = (Real.sqrt 2 : ℂ)⁻¹ := by
    fin_cases b <;> simp [matH]
  have c (b : Fin 2) : matH b 0 = (Real.sqrt 2 : ℂ)⁻¹ := by
    fin_cases b <;> simp [matH]
  simp [product,waves,r,c,scale]

def mark (m : Bits 3) : Bits 3 → Bool := fun x => decide (x = m)

theorem query_state (m : Bits 3) (a c : ℂ) :
    run (mark m) [none] (a • product (waves 0) + (c * scale 3) • ket m) =
      a • product (waves 0) + ((-2 * a - c) * scale 3) • ket m := by
  funext x
  change (phaseOracle (mark m)).mulVec _ x = _
  have e (v : Amp 3) : (phaseOracle (mark m)).mulVec v x =
      (if mark m x then -1 else 1) * v x := by
    classical
    simp [phaseOracle,Matrix.mulVec,dotProduct,Matrix.diagonal_apply,ite_mul]
  rw [e]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,(wave_zero x).2]
  by_cases h : x = m <;> simp [mark,ket,h] <;> ring

theorem groverStep_run (m : Bits 3) (a c : ℂ) :
    run (mark m) groverStep (a • product (waves 0) + (c * scale 3) • ket m) =
      ((1/2 : ℂ) * a - (1/4 : ℂ) * c) • product (waves 0) + ((2 * a + c) * scale 3) • ket m := by
  let c' : ℂ := -2 * a - c
  let w : Amp 3 := a • ket (0 : Bits 3) + (c' * scale 3) • product (waves m)
  have w0 : w 0 = (3/4 : ℂ) * a - (1/8 : ℂ) * c := by
    simp only [w,c',Pi.add_apply,Pi.smul_apply,smul_eq_mul,(wave_zero m).1]
    rw [show ket (0 : Bits 3) 0 = 1 by simp [ket],mul_assoc,← sq,scale_sq]
    rw [show ((2 : ℂ) ^ 3)⁻¹ = (1/8 : ℂ) by norm_num]
    ring
  have prep : run (mark m) ([none] ++ walsh)
      (a • product (waves 0) + (c * scale 3) • ket m) = w := by
    rw [append,query_state,plus,linear,linear,walsh,second,transform]
  have back : run (mark m) walsh w =
      a • product (waves 0) + (c' * scale 3) • ket m := by
    unfold w walsh
    rw [plus,linear,linear,transform,second]
  rw [groverStep,append,append,prep,reflect_run,minus,linear,back,w0,walsh,transform]
  funext x
  simp only [c',Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem amplitude (m : Bits 3) :
    (OCircuit.mat (mark m) circuit).mulVec (ket0 3) m = (11/4 : ℂ) * scale 3 := by
  have init : run (mark m) walsh (ket0 3) =
      (1 : ℂ) • product (waves 0) + ((0 : ℂ) * scale 3) • ket m := by
    change run (mark m) walsh (ket (0 : Bits 3)) = _
    rw [walsh,transform]
    simp
  rw [run_eq,circuit,append,append,init,groverStep_run,groverStep_run]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,(wave_zero m).2]
  rw [show ket m m = 1 by simp [ket]]
  ring

theorem probability (m : Bits 3) :
    Complex.normSq ((OCircuit.mat (mark m) circuit).mulVec (ket0 3) m) = (121 : ℝ) / 128 := by
  rw [amplitude]
  norm_num [scale,Complex.normSq_ofReal,← sq,Real.sq_sqrt]

end PEqualBQP.Outside.L_sep_8

theorem PEqualBQP.Outside.L_sep_8 :
    ∃ C : PEqualBQP.OCircuit 3, PEqualBQP.OCircuit.queries C = 2 ∧ ∀ m : PEqualBQP.Bits 3, Complex.normSq (Matrix.mulVec (PEqualBQP.OCircuit.mat (fun x => decide (x = m)) C) (PEqualBQP.ket0 3) m) = (121 : ℝ) / 128 := by
  exact ⟨PEqualBQP.Outside.L_sep_8.circuit, PEqualBQP.Outside.L_sep_8.two_queries,
    PEqualBQP.Outside.L_sep_8.probability⟩
