import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_sim_38

open PEqualBQP

def cnotMap {n : ℕ} (c t : Fin n) (x : Bits n) : Bits n := Function.update x t (x t + x c)

def gmap {n : ℕ} : Gate n → Bits n → Bits n
  | .CNOT c t => cnotMap c t
  | .X q => fun x => Function.update x q (x q + 1)
  | _ => id

def pushT {n : ℕ} : List (Gate n) → Bits n → Bits n
  | [] => id
  | g :: l => pushT l ∘ gmap g

lemma pushT_append {n : ℕ} (l1 l2 : List (Gate n)) : pushT (l1 ++ l2) = pushT l2 ∘ pushT l1 := by
  induction l1 with
  | nil => rfl
  | cons g l ih => simp only [List.cons_append, pushT, ih]; rfl

def IsCX {n : ℕ} (l : List (Gate n)) : Prop := ∀ g ∈ l, ∃ c t, c ≠ t ∧ g = Gate.CNOT c t

lemma f2_add_self (a : Fin 2) : a + a = 0 := by revert a; decide

lemma cnotMap_invol {n : ℕ} (c t : Fin n) (hct : c ≠ t) : Function.Involutive (cnotMap c t) := by
  intro x
  funext i
  simp only [cnotMap, Function.update_apply]
  by_cases hi : i = t
  · subst hi
    simp only [if_true, if_neg hct]
    generalize x i = p; generalize x c = q; revert p q; decide
  · simp [hi]

lemma pushT_bij {n : ℕ} (l : List (Gate n)) (hl : IsCX l) : Function.Bijective (pushT l) := by
  induction l with
  | nil => exact Function.bijective_id
  | cons g l ih =>
    obtain ⟨c, t, hct, rfl⟩ := hl g List.mem_cons_self
    exact (ih (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))).comp (cnotMap_invol c t hct).bijective

lemma cnotMap_add {n : ℕ} (c t : Fin n) (x y : Bits n) :
    cnotMap c t (x + y) = cnotMap c t x + cnotMap c t y := by
  funext i
  simp only [cnotMap, Function.update_apply, Pi.add_apply]
  split_ifs with h
  · subst h
    generalize x i = p; generalize x c = q; generalize y i = r; generalize y c = s
    revert p q r s; decide
  · rfl

lemma cnotMap_zero {n : ℕ} (c t : Fin n) : cnotMap c t 0 = 0 := by
  funext i
  simp only [cnotMap, Function.update_apply, Pi.zero_apply]
  split_ifs <;> rfl

lemma pushT_add {n : ℕ} (l : List (Gate n)) (hl : IsCX l) (x y : Bits n) :
    pushT l (x + y) = pushT l x + pushT l y := by
  induction l generalizing x y with
  | nil => rfl
  | cons g l ih =>
    obtain ⟨c, t, hct, rfl⟩ := hl g List.mem_cons_self
    simp only [pushT, Function.comp, gmap, cnotMap_add]
    exact ih (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')) _ _

lemma pushT_zero {n : ℕ} (l : List (Gate n)) (hl : IsCX l) : pushT l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    obtain ⟨c, t, hct, rfl⟩ := hl g List.mem_cons_self
    simp only [pushT, Function.comp, gmap, cnotMap_zero]
    exact ih (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))

lemma lin_sum {n m : ℕ} (T : Bits n → Bits n) (hadd : ∀ x y, T (x + y) = T x + T y)
    (h0 : T 0 = 0) (u : Fin m → Fin 2) (V : Fin m → Bits n) :
    T (fun q => ∑ r, u r * V r q) = fun q => ∑ r, u r * T (V r) q := by
  let F : Bits n →+ Bits n := ⟨⟨T, h0⟩, hadd⟩
  have e1 : (fun q => ∑ r, u r * V r q) = ∑ r, (fun q => u r * V r q) := by
    funext q; simp [Finset.sum_apply]
  have hs : ∀ r, T (fun q => u r * V r q) = fun q => u r * T (V r) q := by
    intro r
    have : u r = 0 ∨ u r = 1 := by
      generalize u r = a; revert a; decide
    rcases this with h | h
    · simp only [h, zero_mul]; exact h0
    · simp only [h, one_mul]
  have : T (∑ r, (fun q => u r * V r q)) = ∑ r, T (fun q => u r * V r q) := map_sum F _ _
  rw [e1, this]
  funext q
  simp [Finset.sum_apply, hs]

def ev {n : ℕ} (q : Fin n) : Bits n := fun i => if i = q then 1 else 0

lemma clear_map {n : ℕ} (j : Fin n) (ts : List (Fin n)) (hnd : ts.Nodup) (hj : j ∉ ts)
    (x : Bits n) :
    pushT (ts.map (fun t => Gate.CNOT j t)) x = fun i => if i ∈ ts then x i + x j else x i := by
  induction ts generalizing x with
  | nil => funext i; simp [pushT]
  | cons t ts ih =>
    have ht : t ∉ ts := (List.nodup_cons.1 hnd).1
    have hnd' := (List.nodup_cons.1 hnd).2
    have hjt : j ≠ t := fun e => hj (e ▸ List.mem_cons_self)
    have hj' : j ∉ ts := fun h => hj (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, pushT, Function.comp, gmap]
    rw [ih hnd' hj']
    funext i
    simp only [cnotMap, Function.update_apply, List.mem_cons]
    by_cases hit : i = t
    · subst hit
      simp [ht]
    · simp only [hit, false_or, if_false, if_neg hjt]


lemma f2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma gauss {n k : ℕ} (hkn : k ≤ n) (G : Fin k → Bits n)
    (hind : ∀ u v : Bits k, (fun q => ∑ r, u r * G r q) = (fun q => ∑ r, v r * G r q) → u = v) :
    ∀ j, j ≤ k → ∃ l : List (Gate n), IsCX l ∧
      ∀ r : Fin k, r.val < j → pushT l (ev (Fin.castLE hkn r)) = G r := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨[], fun g hg => by simp at hg, fun r hr => absurd hr (Nat.not_lt_zero _)⟩
  | succ j ih =>
    intro hj
    obtain ⟨l, hl, hG⟩ := ih (by omega)
    set jk : Fin k := ⟨j, by omega⟩ with hjk
    set jn : Fin n := Fin.castLE hkn jk with hjn
    have hjnv : jn.val = j := rfl
    obtain ⟨h, hh⟩ := (pushT_bij l hl).2 (G jk)
    have hpiv : ∃ q : Fin n, j ≤ q.val ∧ h q = 1 := by
      by_contra hno
      have hz : ∀ q : Fin n, j ≤ q.val → h q = 0 := by
        intro q hq
        have hne : h q ≠ 1 := fun e => hno ⟨q, hq, e⟩
        rcases f2_cases (h q) with h0 | h1
        · exact h0
        · exact absurd h1 hne
      let u1 : Bits k := fun r => if r.val < j then h (Fin.castLE hkn r) else 0
      let u2 : Bits k := fun r => if r = jk then 1 else 0
      have hhexp : h = fun q => ∑ r, u1 r * ev (Fin.castLE hkn r) q := by
        funext q
        by_cases hq : q.val < j
        · have hqk : q.val < k := by omega
          rw [Finset.sum_eq_single (⟨q.val, hqk⟩ : Fin k)]
          · have : Fin.castLE hkn (⟨q.val, hqk⟩ : Fin k) = q := Fin.ext rfl
            simp only [u1, ev, this, if_true, mul_one, show (⟨q.val, hqk⟩ : Fin k).val = q.val from rfl,
              if_pos hq]
          · intro r _ hr
            have : q ≠ Fin.castLE hkn r := by
              intro e; apply hr; apply Fin.ext
              have := congrArg Fin.val e
              simp only [Fin.coe_castLE] at this
              show r.val = q.val
              omega
            simp only [ev, if_neg this, mul_zero]
          · simp
        · rw [hz q (by omega)]
          symm
          apply Finset.sum_eq_zero
          intro r _
          by_cases e : q = Fin.castLE hkn r
          · have : ¬ r.val < j := by
              intro hr; apply hq; rw [e]; exact hr
            simp only [u1, if_neg this, zero_mul]
          · simp only [ev, if_neg e, mul_zero]
      have e1 : pushT l h = fun q => ∑ r, u1 r * G r q := by
        rw [hhexp, lin_sum _ (pushT_add l hl) (pushT_zero l hl)]
        funext q
        apply Finset.sum_congr rfl
        intro r _
        by_cases hr : r.val < j
        · rw [hG r hr]
        · simp only [u1, if_neg hr, zero_mul]
      have e2 : G jk = fun q => ∑ r, u2 r * G r q := by
        funext q
        rw [Finset.sum_eq_single jk]
        · simp [u2]
        · intro r _ hr
          simp [u2, hr]
        · simp
      have := hind u1 u2 (by rw [← e1, hh, ← e2])
      have := congrFun this jk
      simp [u1, u2, jk] at this
    obtain ⟨q, hqj, hq1⟩ := hpiv
    let ts : List (Fin n) := (Finset.univ.filter (fun t => t ≠ jn ∧ h t = 1)).toList
    have hnd : ts.Nodup := Finset.nodup_toList _
    have hmem : ∀ i, i ∈ ts ↔ (i ≠ jn ∧ h i = 1) := by intro i; simp [ts]
    have hjts : jn ∉ ts := by rw [hmem]; simp
    let Cl : List (Gate n) := ts.map (fun t => Gate.CNOT jn t)
    have hClx : ∀ x : Bits n, x jn = 0 → pushT Cl x = x := by
      intro x hx
      rw [clear_map jn ts hnd hjts x]
      funext i
      split_ifs <;> simp [hx]
    have hClj : pushT Cl (ev jn) = fun i => if i = jn then 1 else h i := by
      rw [clear_map jn ts hnd hjts]
      funext i
      by_cases hi : i = jn
      · subst hi; simp [hjts, ev]
      · simp only [if_neg hi, ev, if_true, zero_add]
        by_cases hit : i ∈ ts
        · rw [if_pos hit]; exact ((hmem i).1 hit).2.symm
        · rw [if_neg hit]
          have : h i ≠ 1 := fun e => hit ((hmem i).2 ⟨hi, e⟩)
          rcases f2_cases (h i) with h0 | h1
          · exact h0.symm
          · exact absurd h1 this
    have hClcx : IsCX Cl := by
      intro g hg
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hg
      exact ⟨jn, t, fun e => ((hmem t).1 ht).1 e.symm, rfl⟩
    have hevr : ∀ r : Fin k, r.val < j → ev (Fin.castLE hkn r) jn = 0 := by
      intro r hr
      have : jn ≠ Fin.castLE hkn r := by
        intro e; have := congrArg Fin.val e; simp [hjnv] at this; omega
      simp [ev, this]
    rcases f2_cases (h jn) with hj0 | hj1
    · -- pivot needed
      have hqn : q ≠ jn := by intro e; rw [e, hj0] at hq1; exact absurd hq1 (by decide)
      refine ⟨(Cl ++ [Gate.CNOT q jn]) ++ l, ?_, ?_⟩
      · intro g hg
        rcases List.mem_append.1 hg with hg | hg
        · rcases List.mem_append.1 hg with hg | hg
          · exact hClcx g hg
          · simp at hg; exact ⟨q, jn, hqn, hg⟩
        · exact hl g hg
      · intro r hr
        rw [pushT_append, pushT_append]
        simp only [Function.comp, pushT, gmap]
        by_cases hrj : r.val < j
        · rw [hClx _ (hevr r hrj)]
          have hq0 : ev (Fin.castLE hkn r) q = 0 := by
            have : q ≠ Fin.castLE hkn r := by
              intro e; have := congrArg Fin.val e; simp at this; omega
            simp [ev, this]
          have : cnotMap q jn (ev (Fin.castLE hkn r)) = ev (Fin.castLE hkn r) := by
            funext i
            simp only [cnotMap, Function.update_apply]
            split_ifs with hi
            · subst hi; rw [hevr r hrj, hq0]; rfl
            · rfl
          simp only [Function.id_comp, id]
          rw [this, hG r hrj]
        · have hr' : r = jk := Fin.ext (by simp [jk]; omega)
          subst hr'
          rw [← hjn, hClj]
          have : cnotMap q jn (fun i => if i = jn then 1 else h i) = h := by
            funext i
            simp only [cnotMap, Function.update_apply]
            by_cases hi : i = jn
            · subst hi
              simp only [if_true, if_neg hqn, hq1, hj0]
              decide
            · simp [hi]
          simp only [Function.id_comp, id]
          rw [this, hh]
    · refine ⟨Cl ++ l, ?_, ?_⟩
      · intro g hg
        rcases List.mem_append.1 hg with hg | hg
        · exact hClcx g hg
        · exact hl g hg
      · intro r hr
        rw [pushT_append]
        simp only [Function.comp]
        by_cases hrj : r.val < j
        · rw [hClx _ (hevr r hrj), hG r hrj]
        · have hr' : r = jk := Fin.ext (by simp [jk]; omega)
          subst hr'
          rw [← hjn, hClj]
          have : (fun i => if i = jn then 1 else h i) = h := by
            funext i; by_cases hi : i = jn
            · subst hi; simp [hj1]
            · simp [hi]
          rw [this, hh]

end PEqualBQP.Outside.L_sim_38

namespace PEqualBQP.Outside.L_sim_38
open PEqualBQP
noncomputable def c : ℂ := 1 / (Real.sqrt 2 : ℂ)

lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma c_mul_c : c * c = 1 / 2 := by
  dsimp only [c]
  rw [div_mul_div_comm, one_mul, ← sq, sqrt2_sq]

def sign (a : Fin 2) : ℂ := if a = 0 then 1 else -1

def phase (b a : Fin 2) : ℂ := if b = 1 ∧ a = 1 then -1 else 1

lemma phase_hadamard (b a : Fin 2) :
    phase b 0 + sign a * phase b 1 = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [phase, sign]

lemma neg_one_pow_eq_ite (k : ℕ) :
    (if decide (k % 2 = 1) then (-1 : ℂ) else 1) = (-1 : ℂ) ^ k := by
  have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · conv_rhs => rw [hdiv, h0, add_zero, pow_mul]
    simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
    norm_num
  · conv_rhs => rw [hdiv, h1, pow_add, pow_mul]
    simp only [h1, decide_true, ↓reduceIte]
    norm_num

lemma neg_one_pow_mul_eq_phase (b a : Fin 2) :
    (-1 : ℂ) ^ ((b : ℕ) * (a : ℕ)) = phase b a := by
  fin_cases b <;> fin_cases a <;> norm_num [phase]

lemma phase_dot (s x : Bits 3) :
    (if dot s x then (-1 : ℂ) else 1) =
      phase (s 0) (x 0) * phase (s 1) (x 1) * phase (s 2) (x 2) := by
  unfold dot
  rw [neg_one_pow_eq_ite, Fin.sum_univ_three, pow_add, pow_add]
  simp only [neg_one_pow_mul_eq_phase]

lemma sum_bits_eq_update {n : ℕ} (q : Fin n) (x : Bits n) (f : Bits n → ℂ)
    (hf : ∀ z, (¬ ∀ j, j ≠ q → z j = x j) → f z = 0) :
    ∑ z : Bits n, f z = f (Function.update x q 0) + f (Function.update x q 1) := by
  have hne : Function.update x q 0 ≠ Function.update x q 1 := by
    intro h
    have hq := congrFun h q
    simp at hq
  rw [← Finset.sum_subset (Finset.subset_univ
    ({Function.update x q 0, Function.update x q 1} : Finset (Bits n)))]
  · exact Finset.sum_pair hne
  · intro z _ hz
    apply hf
    intro hall
    apply hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    generalize hzq : z q = a
    fin_cases a
    · left
      funext j
      by_cases hj : j = q
      · subst hj; simpa using hzq
      · rw [Function.update_of_ne hj]; exact hall j hj
    · right
      funext j
      by_cases hj : j = q
      · subst hj; simpa using hzq
      · rw [Function.update_of_ne hj]; exact hall j hj

lemma onQubit_mulVec {n : ℕ} (q : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Amp n) (x : Bits n) :
    Matrix.mulVec (onQubit q g) v x =
      g (x q) 0 * v (Function.update x q 0) + g (x q) 1 * v (Function.update x q 1) := by
  rw [Matrix.mulVec, dotProduct, sum_bits_eq_update q x]
  · have h0 : ∀ j, j ≠ q → x j = Function.update x q 0 j :=
      fun j hj => (Function.update_of_ne hj _ _).symm
    have h1 : ∀ j, j ≠ q → x j = Function.update x q 1 j :=
      fun j hj => (Function.update_of_ne hj _ _).symm
    simp only [onQubit, Matrix.of_apply, Function.update_self, ite_eq_left h0, ite_eq_left h1]
  · intro z hz
    have hxz : ¬ ∀ j, j ≠ q → x j = z j := fun h => hz (fun j hj => (h j hj).symm)
    simp [onQubit, hxz]

lemma gateH_mulVec {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    Matrix.mulVec (Gate.H q).mat v x =
      c * (v (Function.update x q 0) + sign (x q) * v (Function.update x q 1)) := by
  change Matrix.mulVec (onQubit q matH) v x = _
  rw [onQubit_mulVec]
  generalize hxq : x q = a
  fin_cases a <;> simp [matH, c, sign] <;> ring

noncomputable def run {n : ℕ} (C : Circuit n) (v : Amp n) : Amp n := (Circuit.mat C).mulVec v

lemma foldl_mat {n : ℕ} (C : Circuit n) (U : Op n) :
    C.foldl (fun U g => g.mat * U) U = Circuit.mat C * U := by
  induction C generalizing U with
  | nil => simp [Circuit.mat]
  | cons g C ih =>
    simp only [List.foldl_cons, Circuit.mat]
    rw [ih, ih (g.mat * 1), mul_one, Matrix.mul_assoc]

lemma mat_append {n : ℕ} (A B : Circuit n) : Circuit.mat (A ++ B) = Circuit.mat B * Circuit.mat A := by
  conv_lhs => rw [Circuit.mat, List.foldl_append]
  rw [foldl_mat B]
  rfl

lemma run_append {n : ℕ} (A B : Circuit n) (v : Amp n) : run (A ++ B) v = run B (run A v) := by
  simp only [run, mat_append, Matrix.mulVec_mulVec]

lemma run_cons {n : ℕ} (g : Gate n) (l : Circuit n) (v : Amp n) :
    run (g :: l) v = run l (g.mat.mulVec v) := by
  rw [show g :: l = [g] ++ l from rfl, run_append]
  simp [run, Circuit.mat]

lemma run_nil {n : ℕ} (v : Amp n) : run [] v = v := by simp [run, Circuit.mat]

lemma matX_eq (p q : Fin 2) : matX p q = if q = p + 1 then 1 else 0 := by
  fin_cases p <;> fin_cases q <;> simp [matX] <;> decide

lemma cnot_entry {n : ℕ} (c t : Fin n) (hct : c ≠ t) (x y : Bits n) :
    (Gate.CNOT c t).mat x y = if y = cnotMap c t x then 1 else 0 := by
  simp only [Gate.mat, controlled, Matrix.of_apply, if_neg hct]
  rcases f2_cases (x c) with h1 | h1
  · have : cnotMap c t x = x := by simp [cnotMap, h1]
    rw [if_pos h1, this]
    exact if_congr eq_comm rfl rfl
  · rw [if_neg (by rw [h1]; decide)]
    have hiff : y = cnotMap c t x ↔ (∀ j, j ≠ t → x j = y j) ∧ y t = x t + 1 := by
      constructor
      · rintro rfl
        refine ⟨fun j hj => ?_, ?_⟩
        · simp [cnotMap, Function.update_of_ne hj]
        · simp [cnotMap, h1]
      · rintro ⟨h2, h3⟩
        funext j
        by_cases hj : j = t
        · subst hj; simp [cnotMap, h3, h1]
        · simp [cnotMap, Function.update_of_ne hj, h2 j hj]
    rw [matX_eq]
    by_cases hA : ∀ j, j ≠ t → x j = y j
    · rw [if_pos hA]
      by_cases hB : y t = x t + 1
      · rw [if_pos hB, if_pos (hiff.2 ⟨hA, hB⟩)]
      · rw [if_neg hB, if_neg (fun e => hB (hiff.1 e).2)]
    · rw [if_neg hA, if_neg (fun e => hA (hiff.1 e).1)]

lemma cnot_vec {n : ℕ} (c t : Fin n) (hct : c ≠ t) (v : Amp n) :
    (Gate.CNOT c t).mat.mulVec v = fun x => v (cnotMap c t x) := by
  funext x
  rw [Matrix.mulVec, dotProduct]
  simp only [cnot_entry c t hct, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

lemma x_vec {n : ℕ} (q : Fin n) (v : Amp n) :
    (Gate.X q).mat.mulVec v = fun x => v (Function.update x q (x q + 1)) := by
  funext x
  change Matrix.mulVec (onQubit q matX) v x = _
  rw [onQubit_mulVec]
  rcases f2_cases (x q) with h | h <;> simp [h, matX]

lemma s_vec {n : ℕ} (q : Fin n) (v : Amp n) :
    (Gate.S q).mat.mulVec v = fun x => (if x q = 1 then Complex.I else 1) * v x := by
  funext x
  change Matrix.mulVec (onQubit q matS) v x = _
  rw [onQubit_mulVec]
  rcases f2_cases (x q) with h | h
  · have : Function.update x q 0 = x := by rw [← h]; exact Function.update_eq_self q x
    simp [h, matS, this]
  · have : Function.update x q 1 = x := by rw [← h]; exact Function.update_eq_self q x
    simp [h, matS, this]

lemma cz_vec {n : ℕ} (a b : Fin n) (hab : a ≠ b) (v : Amp n) :
    (Gate.CZ a b).mat.mulVec v = fun x => (if x a = 1 ∧ x b = 1 then -1 else 1) * v x := by
  funext x
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single x]
  · simp only [Gate.mat, controlled, Matrix.of_apply, if_neg hab]
    rcases f2_cases (x a) with h | h <;> rcases f2_cases (x b) with h' | h' <;> simp [h, h', matZ]
  · intro y hy
    simp only [Gate.mat, controlled, Matrix.of_apply, if_neg hab]
    split_ifs with h1 h2 h3
    · exact absurd h2.symm hy
    · simp
    · have hyb : y b ≠ x b := by
        intro e; apply hy; funext j; by_cases hj : j = b
        · subst hj; exact e
        · exact (h3 j hj).symm
      rcases f2_cases (x b) with h | h <;> rcases f2_cases (y b) with h' | h' <;>
        simp_all [matZ]
    · simp

/-! ## phase-affine states -/

def psi {n k : ℕ} (A : Bits k → Bits n) (f : Bits k → ℂ) : Amp n :=
  fun x => ∑ u, if A u = x then f u else 0

def IsPerm {n : ℕ} (l : List (Gate n)) : Prop :=
  ∀ g ∈ l, (∃ c t, c ≠ t ∧ g = Gate.CNOT c t) ∨ ∃ q, g = Gate.X q

lemma xmap_invol {n : ℕ} (q : Fin n) : Function.Involutive (fun x : Bits n => Function.update x q (x q + 1)) := by
  intro x
  funext i
  by_cases hi : i = q
  · subst hi; simp only [Function.update_self]; generalize x i = p; revert p; decide
  · simp [hi]

lemma run_perm {n k : ℕ} (l : List (Gate n)) (hl : IsPerm l) (A : Bits k → Bits n) (f : Bits k → ℂ) :
    run l (psi A f) = psi (pushT l ∘ A) f := by
  induction l generalizing A with
  | nil => simp [run_nil, pushT]
  | cons g l ih =>
    rw [run_cons]
    have hl' : IsPerm l := fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')
    have key : g.mat.mulVec (psi A f) = psi (gmap g ∘ A) f := by
      rcases hl g List.mem_cons_self with ⟨c, t, hct, rfl⟩ | ⟨q, rfl⟩
      · rw [cnot_vec c t hct]
        funext x
        simp only [psi, Function.comp, gmap]
        apply Finset.sum_congr rfl
        intro u _
        have : (A u = cnotMap c t x) ↔ (cnotMap c t (A u) = x) :=
          ⟨fun h => by rw [h, cnotMap_invol c t hct], fun h => by rw [← h, cnotMap_invol c t hct]⟩
        exact if_congr this rfl rfl
      · rw [x_vec q]
        funext x
        simp only [psi, Function.comp, gmap]
        apply Finset.sum_congr rfl
        intro u _
        have := xmap_invol q
        have : (A u = Function.update x q (x q + 1)) ↔
            (Function.update (A u) q (A u q + 1) = x) :=
          ⟨fun h => by rw [h]; exact xmap_invol q x, fun h => by rw [← h]; exact (xmap_invol q (A u)).symm⟩
        exact if_congr this rfl rfl
    rw [key, ih hl']
    rfl

def dmap {n : ℕ} : Gate n → Bits n → ℂ
  | .S q => fun x => if x q = 1 then Complex.I else 1
  | .CZ a b => fun x => if x a = 1 ∧ x b = 1 then -1 else 1
  | _ => fun _ => 1

def IsDiag {n : ℕ} (l : List (Gate n)) : Prop :=
  ∀ g ∈ l, (∃ q, g = Gate.S q) ∨ ∃ a b, a ≠ b ∧ g = Gate.CZ a b

lemma run_diag {n k : ℕ} (l : List (Gate n)) (hl : IsDiag l) (A : Bits k → Bits n) (f : Bits k → ℂ) :
    run l (psi A f) = psi A (fun u => (l.map (fun g => dmap g (A u))).prod * f u) := by
  induction l generalizing f with
  | nil => simp [run_nil]
  | cons g l ih =>
    rw [run_cons]
    have hl' : IsDiag l := fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')
    have key : g.mat.mulVec (psi A f) = psi A (fun u => dmap g (A u) * f u) := by
      have hd : g.mat.mulVec (psi A f) = fun x => dmap g x * psi A f x := by
        rcases hl g List.mem_cons_self with ⟨q, rfl⟩ | ⟨a, b, hab, rfl⟩
        · rw [s_vec]; rfl
        · rw [cz_vec a b hab]; rfl
      rw [hd]
      funext x
      simp only [psi, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      split_ifs with h
      · rw [h]
      · simp
    rw [key, ih hl']
    congr 1
    funext u
    simp only [List.map_cons, List.prod_cons]
    ring

end PEqualBQP.Outside.L_sim_38

namespace PEqualBQP.Outside.L_sim_38
open PEqualBQP

def Wn {n : ℕ} (hn : 0 < n) (r : ℕ) : Fin n := ⟨r % n, Nat.mod_lt _ hn⟩

lemma Wn_val {n : ℕ} (hn : 0 < n) (r : ℕ) (hr : r < n) : (Wn hn r).val = r := Nat.mod_eq_of_lt hr

def Hl {n : ℕ} (hn : 0 < n) (j : ℕ) : List (Gate n) := (List.range j).map (fun r => Gate.H (Wn hn r))

lemma H_stage {n : ℕ} (hn : 0 < n) : ∀ j, j ≤ n →
    run (Hl hn j) (ket0 n) = fun x => if (∀ q : Fin n, j ≤ q.val → x q = 0) then c ^ j else 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    funext x
    simp only [Hl, List.range_zero, List.map_nil, run_nil, ket0, pow_zero, Nat.zero_le, true_implies]
    exact if_congr ⟨fun h q => by rw [h]; rfl, fun h => funext h⟩ rfl rfl
  | succ j ih =>
    intro hj
    have hq : (Wn hn j).val = j := Wn_val hn j (by omega)
    rw [Hl, List.range_succ, List.map_append, run_append, ← Hl, ih (by omega)]
    simp only [List.map_cons, List.map_nil, run_cons, run_nil]
    funext x
    rw [gateH_mulVec]
    have h1 : ¬ ∀ q : Fin n, j ≤ q.val → Function.update x (Wn hn j) 1 q = 0 := by
      intro h
      have := h (Wn hn j) (by omega)
      rw [Function.update_self] at this
      exact absurd this (by decide)
    have h0 : (∀ q : Fin n, j ≤ q.val → Function.update x (Wn hn j) 0 q = 0) ↔
        ∀ q : Fin n, j + 1 ≤ q.val → x q = 0 := by
      constructor
      · intro h q hq'
        have := h q (by omega)
        rwa [Function.update_of_ne (fun e => by rw [e] at hq'; omega)] at this
      · intro h q hq'
        by_cases e : q = Wn hn j
        · rw [e, Function.update_self]
        · rw [Function.update_of_ne e]
          apply h
          have : q.val ≠ j := fun e' => e (Fin.ext (by rw [e', hq]))
          omega
    rw [if_neg h1, mul_zero, add_zero]
    by_cases hc : ∀ q : Fin n, j + 1 ≤ q.val → x q = 0
    · rw [if_pos (h0.2 hc), if_pos hc, pow_succ]; ring
    · rw [if_neg (fun h => hc (h0.1 h)), if_neg hc, mul_zero]

def iota {n k : ℕ} (hkn : k ≤ n) (u : Bits k) : Bits n :=
  fun q => if h : q.val < k then u ⟨q.val, h⟩ else 0

lemma iota_castLE {n k : ℕ} (hkn : k ≤ n) (u : Bits k) (r : Fin k) :
    iota hkn u (Fin.castLE hkn r) = u r := by
  simp [iota, r.isLt]

lemma psi_iota_const {n k : ℕ} (hkn : k ≤ n) (c0 : ℂ) :
    psi (iota hkn) (fun _ => c0) = fun x => if (∀ q : Fin n, k ≤ q.val → x q = 0) then c0 else 0 := by
  funext x
  simp only [psi]
  by_cases hx : ∀ q : Fin n, k ≤ q.val → x q = 0
  · rw [if_pos hx]
    let u0 : Bits k := fun r => x (Fin.castLE hkn r)
    have hu0 : iota hkn u0 = x := by
      funext q
      simp only [iota, u0]
      split_ifs with h
      · rfl
      · exact (hx q (by omega)).symm
    rw [Fintype.sum_eq_single u0]
    · rw [if_pos hu0]
    · intro u hu
      rw [if_neg]
      intro e
      apply hu
      funext r
      rw [← iota_castLE hkn u r, e]
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro u _
    rw [if_neg]
    rintro rfl
    apply hx
    intro q hq
    simp [iota]
    omega

lemma iota_lin {n k : ℕ} (hkn : k ≤ n) (u : Bits k) :
    iota hkn u = fun q => ∑ r, u r * ev (Fin.castLE hkn r) q := by
  funext q
  by_cases hq : q.val < k
  · rw [Finset.sum_eq_single (⟨q.val, hq⟩ : Fin k)]
    · have : Fin.castLE hkn (⟨q.val, hq⟩ : Fin k) = q := Fin.ext rfl
      simp [iota, hq, ev, this]
    · intro r _ hr
      have : q ≠ Fin.castLE hkn r := by
        intro e; apply hr; apply Fin.ext
        have := congrArg Fin.val e
        simp only [Fin.coe_castLE] at this
        show r.val = q.val
        omega
      simp [ev, this]
    · simp
  · simp only [iota, dif_neg hq]
    symm
    apply Finset.sum_eq_zero
    intro r _
    have : q ≠ Fin.castLE hkn r := by
      intro e; apply hq; rw [e]; exact r.isLt
    simp [ev, this]

end PEqualBQP.Outside.L_sim_38

namespace PEqualBQP.Outside.L_sim_38
open PEqualBQP

lemma prod_flatMap' {α : Type} (l : List α) (F : α → List ℂ) :
    (l.flatMap F).prod = (l.map (fun a => (F a).prod)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]

lemma prod_fin {n k : ℕ} (F : Fin k → List (Gate n)) (g : Gate n → ℂ) :
    (((List.finRange k).flatMap F).map g).prod = ∏ r, ((F r).map g).prod := by
  rw [List.map_flatMap, prod_flatMap', Fin.prod_univ_def]

def Sl {n k : ℕ} (hkn : k ≤ n) (L : Fin k → Fin 4) : List (Gate n) :=
  (List.finRange k).flatMap (fun r => List.replicate (L r).val (Gate.S (Fin.castLE hkn r)))

def CZl {n k : ℕ} (hkn : k ≤ n) (Q : Fin k → Fin k → Fin 2) : List (Gate n) :=
  (List.finRange k).flatMap (fun a => (List.finRange k).flatMap (fun b =>
    if a < b ∧ Q a b = 1 then [Gate.CZ (Fin.castLE hkn a) (Fin.castLE hkn b)] else []))

lemma Sl_diag {n k : ℕ} (hkn : k ≤ n) (L : Fin k → Fin 4) : IsDiag (Sl hkn L) := by
  intro g hg
  simp only [Sl, List.mem_flatMap, List.mem_replicate] at hg
  obtain ⟨r, _, _, rfl⟩ := hg
  exact Or.inl ⟨_, rfl⟩

lemma CZl_diag {n k : ℕ} (hkn : k ≤ n) (Q : Fin k → Fin k → Fin 2) : IsDiag (CZl hkn Q) := by
  intro g hg
  simp only [CZl, List.mem_flatMap] at hg
  obtain ⟨a, _, b, _, hg⟩ := hg
  split_ifs at hg with h
  · simp only [List.mem_singleton] at hg
    subst hg
    refine Or.inr ⟨_, _, ?_, rfl⟩
    intro e
    have := congrArg Fin.val e
    simp only [Fin.coe_castLE] at this
    exact absurd (Fin.ext this) (ne_of_lt h.1)
  · simp at hg

lemma Sl_prod {n k : ℕ} (hkn : k ≤ n) (L : Fin k → Fin 4) (u : Bits k) :
    ((Sl hkn L).map (fun g => dmap g (iota hkn u))).prod =
      Complex.I ^ (∑ r : Fin k, (L r : ℕ) * (u r : ℕ)) := by
  rw [Sl, prod_fin, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro r _
  rw [List.map_replicate, List.prod_replicate]
  simp only [dmap, iota_castLE]
  rcases f2_cases (u r) with h | h <;> simp [h]

lemma CZl_prod {n k : ℕ} (hkn : k ≤ n) (Q : Fin k → Fin k → Fin 2) (u : Bits k) :
    ((CZl hkn Q).map (fun g => dmap g (iota hkn u))).prod =
      (-1 : ℂ) ^ (∑ a : Fin k, ∑ b : Fin k,
        if a < b then (Q a b : ℕ) * (u a : ℕ) * (u b : ℕ) else 0) := by
  rw [CZl, prod_fin, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro a _
  rw [prod_fin, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro b _
  by_cases hab : a < b
  · rw [if_pos hab]
    rcases f2_cases (Q a b) with hq | hq
    · have : ¬ (a < b ∧ Q a b = 1) := fun h => by rw [hq] at h; exact absurd h.2 (by decide)
      rw [if_neg this, hq]; simp
    · rw [if_pos ⟨hab, hq⟩, hq]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, dmap,
        iota_castLE]
      rcases f2_cases (u a) with h | h <;> rcases f2_cases (u b) with h' | h' <;> simp [h, h']
  · rw [if_neg hab, if_neg (fun h => hab h.1)]
    simp

lemma sq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := sqrt2_sq

lemma blk_run {n : ℕ} (q : Fin n) (v : Amp n) :
    run [Gate.S q, Gate.H q, Gate.S q, Gate.H q, Gate.S q, Gate.H q] v = fun x => omega * v x := by
  funext x
  simp only [run_cons, run_nil, gateH_mulVec, s_vec, Function.update_idem, Function.update_self]
  have hr0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    exact_mod_cast this.ne'
  have hI3 : Complex.I ^ 3 = - Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, Complex.I_sq]; ring
  rcases f2_cases (x q) with h | h
  · have hx : Function.update x q 0 = x := by rw [← h]; exact Function.update_eq_self q x
    simp [h, hx, sign]
    generalize v x = a
    generalize v (Function.update x q 1) = b
    simp only [omega, c]
    field_simp
    ring_nf
    (try simp only [Complex.I_sq, hI3, hI4, sq2])
    (try ring_nf)
  · have hx : Function.update x q 1 = x := by rw [← h]; exact Function.update_eq_self q x
    simp [h, hx, sign]
    generalize v x = a
    generalize v (Function.update x q 0) = b
    simp only [omega, c]
    field_simp
    ring_nf
    (try simp only [Complex.I_sq, hI3, hI4, sq2])
    (try ring_nf)

end PEqualBQP.Outside.L_sim_38

namespace PEqualBQP.Outside.L_sim_38
open PEqualBQP

lemma x_list {n : ℕ} (qs : List (Fin n)) (hnd : qs.Nodup) (y : Bits n) :
    pushT (qs.map Gate.X) y = fun i => if i ∈ qs then y i + 1 else y i := by
  induction qs generalizing y with
  | nil => funext i; simp [pushT]
  | cons t ts ih =>
    have ht := (List.nodup_cons.1 hnd).1
    have hnd' := (List.nodup_cons.1 hnd).2
    simp only [List.map_cons, pushT, Function.comp, gmap]
    rw [ih hnd']
    funext i
    simp only [Function.update_apply, List.mem_cons]
    by_cases hit : i = t
    · subst hit; simp [ht]
    · simp [hit]

def Gl {n : ℕ} (q : Fin n) : ℕ → List (Gate n)
  | 0 => []
  | p + 1 => Gl q p ++ [Gate.S q, Gate.H q, Gate.S q, Gate.H q, Gate.S q, Gate.H q]

lemma Gl_run {n : ℕ} (q : Fin n) (p : ℕ) (v : Amp n) :
    run (Gl q p) v = fun x => omega ^ p * v x := by
  induction p generalizing v with
  | zero => funext x; simp [Gl, run_nil]
  | succ p ih =>
    rw [Gl, run_append, ih, blk_run]
    funext x
    ring

lemma Gl_mem {n : ℕ} (q : Fin n) (p : ℕ) (g : Gate n) (hg : g ∈ Gl q p) :
    g = Gate.S q ∨ g = Gate.H q := by
  induction p with
  | zero => simp [Gl] at hg
  | succ p ih =>
    simp only [Gl, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with hg | hg | hg | hg | hg | hg | hg
    · exact ih hg
    all_goals (first | exact Or.inl hg | exact Or.inr hg)

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (k : ℕ) (p : Fin 8) (s : PEqualBQP.Bits n) (G : Fin k → PEqualBQP.Bits n) (L : Fin k → Fin 4) (Q : Fin k → Fin k → Fin 2), let aff : PEqualBQP.Bits k → PEqualBQP.Bits n := fun u q => s q + ∑ r : Fin k, u r * G r q; Function.Injective aff → PEqualBQP.IsStabilizerState (fun x : PEqualBQP.Bits n => ∑ u : PEqualBQP.Bits k, if aff u = x then PEqualBQP.omega ^ (p : ℕ) / (Real.sqrt 2 : ℂ) ^ k * Complex.I ^ (∑ r : Fin k, (L r : ℕ) * (u r : ℕ)) * (-1 : ℂ) ^ (∑ a : Fin k, ∑ b : Fin k, if a < b then (Q a b : ℕ) * (u a : ℕ) * (u b : ℕ) else 0) else 0) := by
  intro n hn k p s G L Q aff hinj
  have hkn : k ≤ n := by
    have h := Fintype.card_le_of_injective aff hinj
    simp only [Fintype.card_fun, Fintype.card_fin] at h
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h
  have hn0 : 0 < n := hn
  have hind : ∀ u v : Bits k, (fun q => ∑ r, u r * G r q) = (fun q => ∑ r, v r * G r q) →
      u = v := by
    intro u v e
    apply hinj
    funext q
    show s q + ∑ r, u r * G r q = s q + ∑ r, v r * G r q
    rw [congrFun e q]
  obtain ⟨N, hNcx, hN⟩ := gauss hkn G hind k le_rfl
  set Xl : List (Gate n) := ((List.finRange n).filter (fun q => decide (s q = 1))).map Gate.X
    with hXl
  have hXmem : ∀ i, i ∈ (List.finRange n).filter (fun q => decide (s q = 1)) ↔ s i = 1 := by
    intro i; simp [List.mem_filter]
  have hXnd : ((List.finRange n).filter (fun q => decide (s q = 1))).Nodup :=
    (List.nodup_finRange n).filter _
  have hdiag : IsDiag (Sl hkn L ++ CZl hkn Q) := by
    intro g hg
    rcases List.mem_append.1 hg with h | h
    · exact Sl_diag hkn L g h
    · exact CZl_diag hkn Q g h
  have hNp : IsPerm N := fun g hg => Or.inl (hNcx g hg)
  have hXp : IsPerm Xl := by
    intro g hg
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hg
    exact Or.inr ⟨q, rfl⟩
  refine ⟨Hl hn0 k ++ (Sl hkn L ++ CZl hkn Q) ++ N ++ Xl ++ Gl (Wn hn0 0) p.val, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append] at hg
    rcases hg with (((h | h) | h) | h) | h
    · simp only [Hl, List.mem_map] at h
      obtain ⟨r, _, rfl⟩ := h
      rfl
    · rcases hdiag g (List.mem_append.2 h) with ⟨q, rfl⟩ | ⟨a, b, _, rfl⟩ <;> rfl
    · obtain ⟨c, t, _, rfl⟩ := hNcx g h
      rfl
    · obtain ⟨q, _, rfl⟩ := List.mem_map.1 h
      rfl
    · rcases Gl_mem _ _ g h with rfl | rfl <;> rfl
  · show _ = run _ (ket0 n)
    rw [run_append, run_append, run_append, run_append, H_stage hn0 k hkn, ← psi_iota_const hkn,
      run_diag _ hdiag, run_perm N hNp, run_perm Xl hXp, Gl_run]
    funext x
    simp only [psi, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    have hA : (pushT Xl ∘ pushT N ∘ iota hkn) u = aff u := by
      simp only [Function.comp]
      rw [iota_lin, lin_sum _ (pushT_add N hNcx) (pushT_zero N hNcx), hXl, x_list _ hXnd]
      funext i
      simp only [hN _ (Fin.isLt _), hXmem]
      show _ = s i + ∑ r, u r * G r i
      rcases f2_cases (s i) with h | h
      · rw [if_neg (by rw [h]; decide), h, zero_add]
      · rw [if_pos h, h, add_comm]
    rw [hA]
    split_ifs
    · rw [List.map_append, List.prod_append, Sl_prod, CZl_prod]
      simp only [c, div_pow, one_pow]
      ring
    · simp

end PEqualBQP.Outside.L_sim_38

theorem PEqualBQP.Outside.L_sim_38 : ∀ (n : ℕ), 1 ≤ n → ∀ (k : ℕ) (p : Fin 8) (s : PEqualBQP.Bits n) (G : Fin k → PEqualBQP.Bits n) (L : Fin k → Fin 4) (Q : Fin k → Fin k → Fin 2), let aff : PEqualBQP.Bits k → PEqualBQP.Bits n := fun u q => s q + ∑ r : Fin k, u r * G r q; Function.Injective aff → PEqualBQP.IsStabilizerState (fun x : PEqualBQP.Bits n => ∑ u : PEqualBQP.Bits k, if aff u = x then PEqualBQP.omega ^ (p : ℕ) / (Real.sqrt 2 : ℂ) ^ k * Complex.I ^ (∑ r : Fin k, (L r : ℕ) * (u r : ℕ)) * (-1 : ℂ) ^ (∑ a : Fin k, ∑ b : Fin k, if a < b then (Q a b : ℕ) * (u a : ℕ) * (u b : ℕ) else 0) else 0) :=
  PEqualBQP.Outside.L_sim_38.main
