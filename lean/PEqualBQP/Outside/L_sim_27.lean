import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sim_27.S18

open PEqualBQP

private structure Split (n m N : ℕ) where
  left : Fin n → Fin N
  right : Fin m → Fin N
  il : Function.Injective left
  ir : Function.Injective right
  disjoint : ∀ i j, left i ≠ right j
  cover : ∀ k, (∃ i, k = left i) ∨ (∃ j, k = right j)
  split : Bits N ≃ Bits n × Bits m
  spec : ∀ x, split x = (x ∘ left, x ∘ right)

private def blocks (n m : ℕ) : Split n m (n + m) where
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
    | left i => exact Or.inl ⟨i, rfl⟩
    | right j => exact Or.inr ⟨j, rfl⟩
  split := (Fin.appendEquiv n m).symm
  spec := fun _ => rfl

private def Split.swap {n m N : ℕ} (p : Split n m N) : Split m n N where
  left := p.right
  right := p.left
  il := p.ir
  ir := p.il
  disjoint := fun i j => (p.disjoint j i).symm
  cover := fun k => (p.cover k).symm
  split := p.split.trans (Equiv.prodComm _ _)
  spec := by intro x; rw [Equiv.trans_apply, p.spec]; rfl

private theorem same {n m N : ℕ} (p : Split n m N) (x y : Bits N) :
    x = y ↔ x ∘ p.left = y ∘ p.left ∧ x ∘ p.right = y ∘ p.right := by
  rw [← p.split.injective.eq_iff, p.spec, p.spec, Prod.mk.injEq]

private theorem except {n m N : ℕ} (p : Split n m N) (x y : Bits N) (q : Fin n) :
    (∀ k, k ≠ p.left q → x k = y k) ↔
    (∀ i, i ≠ q → x (p.left i) = y (p.left i)) ∧ x ∘ p.right = y ∘ p.right := by
  constructor
  · intro h
    exact ⟨fun i hi => h _ (p.il.ne hi), funext (fun j => h _ (p.disjoint q j).symm)⟩
  · rintro ⟨hl, hr⟩ k hk
    rcases p.cover k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hl i (fun e => hk (congrArg _ e))
    · exact congrFun hr j

private def place {n N : ℕ} (e : Fin n → Fin N) : Gate n → Gate N
  | .H q => .H (e q)
  | .S q => .S (e q)
  | .Sdg q => .Sdg (e q)
  | .T q => .T (e q)
  | .Tdg q => .Tdg (e q)
  | .X q => .X (e q)
  | .Z q => .Z (e q)
  | .CNOT c t => .CNOT (e c) (e t)
  | .CZ c t => .CZ (e c) (e t)

private theorem clifford_place {n N : ℕ} (e : Fin n → Fin N) (C : Circuit n) (h : C.IsClifford) :
    Circuit.IsClifford (C.map (place e)) := by
  intro a ha
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
  have hT : (place e g).isT = g.isT := by cases g <;> rfl
  exact hT.trans (h g hg)

private theorem entry {n m N : ℕ} (p : Split n m N) (g : Gate n) (x y : Bits N) :
    (place p.left g).mat x y =
      if x ∘ p.right = y ∘ p.right then g.mat (x ∘ p.left) (y ∘ p.left) else 0 := by
  cases g <;>
    simp only [place, Gate.mat, onQubit, controlled, Matrix.of_apply, Function.comp_apply,
      except p x y, same p x y, p.il.eq_iff] <;>
    by_cases h : x ∘ p.right = y ∘ p.right <;> simp [h]

private def tensor {n m N : ℕ} (p : Split n m N) (u : Amp n) (v : Amp m) : Amp N :=
  fun x => u (x ∘ p.left) * v (x ∘ p.right)

private theorem gate_tensor {n m N : ℕ} (p : Split n m N) (g : Gate n) (u : Amp n) (v : Amp m) :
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
      simp only [entry, p.spec, tensor, f, ite_mul, zero_mul]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      simp only [f, Fintype.sum_ite_eq, mul_assoc]

private noncomputable def run {n : ℕ} (C : Circuit n) (v : Amp n) : Amp n :=
  C.foldl (fun w g => g.mat.mulVec w) v

private theorem run_append {n : ℕ} (C D : Circuit n) (v : Amp n) :
    run (C ++ D) v = run D (run C v) := List.foldl_append

private theorem output {n : ℕ} (C : Circuit n) : C.out = run C (ket0 n) := by
  have fold (U : Op n) :
      (C.foldl (fun A g => g.mat * A) U).mulVec (ket0 n) = run C (U.mulVec (ket0 n)) := by
    induction C generalizing U with
    | nil => rfl
    | cons g C ih =>
      rw [List.foldl_cons, ih, ← Matrix.mulVec_mulVec]
      rfl
  simpa only [Circuit.out, Circuit.mat, Matrix.one_mulVec] using fold 1

private theorem run_tensor {n m N : ℕ} (p : Split n m N) (C : Circuit n) (u : Amp n) (v : Amp m) :
    run (C.map (place p.left)) (tensor p u v) = tensor p (run C u) v := by
  induction C generalizing u with
  | nil => rfl
  | cons g C ih =>
    change run (C.map (place p.left)) ((place p.left g).mat.mulVec (tensor p u v)) =
      tensor p (run C (g.mat.mulVec u)) v
    rw [gate_tensor, ih]

private theorem zero_tensor {n m N : ℕ} (p : Split n m N) : ket0 N = tensor p (ket0 n) (ket0 m) := by
  funext x
  have eq : x = 0 ↔ x ∘ p.left = 0 ∧ x ∘ p.right = 0 := same p x 0
  unfold tensor ket0
  simp only [eq]
  split_ifs <;> simp_all

private theorem swap_tensor {n m N : ℕ} (p : Split n m N) (u : Amp n) (v : Amp m) :
    tensor p u v = tensor p.swap v u := by
  funext x
  exact mul_comm _ _

private theorem stabilizer_tensor {n m N : ℕ} (p : Split n m N) (u : Amp n) (v : Amp m)
    (hu : IsStabilizerState u) (hv : IsStabilizerState v) :
    IsStabilizerState (tensor p u v) := by
  obtain ⟨C, hC, rfl⟩ := hu
  obtain ⟨D, hD, rfl⟩ := hv
  refine ⟨C.map (place p.left) ++ D.map (place p.right), ?_, ?_⟩
  · intro g hg
    exact (List.mem_append.mp hg).elim (clifford_place _ C hC g) (clifford_place _ D hD g)
  · rw [output, output, output, zero_tensor p, run_append, run_tensor,
      swap_tensor p _ (ket0 m), swap_tensor p _ (run D _)]
    exact (run_tensor p.swap D _ _).symm

private theorem rank_tensor {n m N : ℕ} (p : Split n m N) (a b : ℕ) (u : Amp n) (v : Amp m)
    (hu : StabRankLE u a) (hv : StabRankLE v b) :
    StabRankLE (tensor p u v) (a * b) := by
  obtain ⟨c, s, hs, rfl⟩ := hu
  obtain ⟨d, t, ht, rfl⟩ := hv
  let E : Fin (a * b) ≃ Fin a × Fin b := finProdFinEquiv.symm
  refine ⟨fun k => c (E k).1 * d (E k).2, fun k => tensor p (s (E k).1) (t (E k).2),
    fun k => stabilizer_tensor p _ _ (hs _) (ht _), ?_⟩
  funext x
  simp only [tensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type' (fun i j =>
    c i * s i (x ∘ p.left) * (d j * t j (x ∘ p.right)))]
  symm
  apply Fintype.sum_equiv E
  intro k
  exact mul_mul_mul_comm _ _ _ _

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma sqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h; have hs := sqrt2_sq; rw [h] at hs; norm_num at hs

private lemma omega_sq : omega ^ 2 = Complex.I := by
  unfold omega
  rw [div_pow, sqrt2_sq]
  have h1 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    ring_nf
    simp [Complex.I_sq]
  rw [h1]
  ring

private lemma star_omega_mul_omega : star omega * omega = 1 := by
  have h1 : star omega = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    simp [omega, sub_eq_add_neg]
  rw [h1]
  unfold omega
  rw [div_mul_div_comm]
  have h2 : (1 - Complex.I) * (1 + Complex.I) = 2 := by
    ring_nf; simp [Complex.I_sq]; norm_num
  have h3 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    simpa only [pow_two] using sqrt2_sq
  rw [h2, h3]; norm_num

private lemma star_omega_mul_I : star omega * Complex.I = omega := by
  rw [← omega_sq, show star omega * omega ^ 2 = (star omega * omega) * omega by ring,
    star_omega_mul_omega, one_mul]

private lemma circuit_out_snoc {n : ℕ} (C : Circuit n) (g : Gate n) :
    Circuit.out (C ++ [g]) = g.mat.mulVec (Circuit.out C) := by
  unfold Circuit.out
  have hmat : Circuit.mat (C ++ [g]) = g.mat * Circuit.mat C := by
    simp only [Circuit.mat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hmat, ← Matrix.mulVec_mulVec]

private lemma out_nil {n : ℕ} : Circuit.out ([] : Circuit n) = ket0 n := by
  simp [Circuit.out, Circuit.mat]

private lemma sum_bits_eq_update {n : ℕ} (q : Fin n) (x : Bits n)
    (f : Bits n → ℂ)
    (hf : ∀ z, (¬ ∀ j, j ≠ q → z j = x j) → f z = 0) :
    ∑ z : Bits n, f z =
      f (Function.update x q 0) + f (Function.update x q 1) := by
  have hne : Function.update x q 0 ≠ Function.update x q 1 := by
    intro h; have hq := congrFun h q; simp at hq
  rw [← Finset.sum_subset (Finset.subset_univ
    ({Function.update x q 0, Function.update x q 1} : Finset (Bits n)))]
  · rw [Finset.sum_pair hne]
  · intro z _ hz
    apply hf; intro hall; apply hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases fin2_cases (z q) with h | h
    · left; funext j; by_cases hj : j = q
      · subst hj; simpa using h
      · rw [Function.update_of_ne hj]; exact hall j hj
    · right; funext j; by_cases hj : j = q
      · subst hj; simpa using h
      · rw [Function.update_of_ne hj]; exact hall j hj

private lemma mulVec_H {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.H q).mat.mulVec v x =
      (v (Function.update x q 0) +
        (if x q = 0 then 1 else -1) * v (Function.update x q 1)) / (Real.sqrt 2 : ℂ) := by
  change ∑ z : Bits n, onQubit q matH x z * v z = _
  rw [sum_bits_eq_update q x]
  · have h0 : ∀ j, j ≠ q → x j = Function.update x q 0 j :=
      fun j hj => (Function.update_of_ne hj _ _).symm
    have h1 : ∀ j, j ≠ q → x j = Function.update x q 1 j :=
      fun j hj => (Function.update_of_ne hj _ _).symm
    simp only [onQubit, Matrix.of_apply, Function.update_self]
    rw [if_pos h0, if_pos h1]
    rcases fin2_cases (x q) with hq | hq <;> simp [hq, matH] <;> ring
  · intro z hz
    have hxz : ¬ ∀ j, j ≠ q → x j = z j := fun h => hz fun j hj => (h j hj).symm
    simp only [onQubit, Matrix.of_apply]
    rw [if_neg hxz, zero_mul]

private lemma mulVec_S {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.S q).mat.mulVec v x = (if x q = 0 then 1 else Complex.I) * v x := by
  change ∑ z : Bits n, onQubit q matS x z * v z = _
  rw [Finset.sum_eq_single x]
  · simp only [onQubit, Matrix.of_apply, implies_true, ite_true]
    rcases fin2_cases (x q) with hq | hq <;> simp [hq, matS]
  · intro z _ hzx
    simp only [onQubit, Matrix.of_apply]
    by_cases hall : ∀ j, j ≠ q → x j = z j
    · rw [if_pos hall]
      have hqne : x q ≠ z q := by
        intro hq; apply hzx; funext j; by_cases hj : j = q
        · subst hj; exact hq.symm
        · exact (hall j hj).symm
      rcases fin2_cases (x q) with ha | ha <;> rcases fin2_cases (z q) with hb | hb
      · exact absurd (ha.trans hb.symm) hqne
      · simp [matS, ha, hb]
      · simp [matS, ha, hb]
      · exact absurd (ha.trans hb.symm) hqne
    · rw [if_neg hall, zero_mul]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma mulVec_Sdg {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.Sdg q).mat.mulVec v x = (if x q = 0 then 1 else -Complex.I) * v x := by
  change ∑ z : Bits n, onQubit q matSdg x z * v z = _
  rw [Finset.sum_eq_single x]
  · simp only [onQubit, Matrix.of_apply, implies_true, ite_true]
    rcases fin2_cases (x q) with hq | hq <;> simp [hq, matSdg]
  · intro z _ hzx
    simp only [onQubit, Matrix.of_apply]
    by_cases hall : ∀ j, j ≠ q → x j = z j
    · rw [if_pos hall]
      have hqne : x q ≠ z q := by
        intro hq; apply hzx; funext j; by_cases hj : j = q
        · subst hj; exact hq.symm
        · exact (hall j hj).symm
      rcases fin2_cases (x q) with ha | ha <;> rcases fin2_cases (z q) with hb | hb
      · exact absurd (ha.trans hb.symm) hqne
      · simp [matSdg, ha, hb]
      · simp [matSdg, ha, hb]
      · exact absurd (ha.trans hb.symm) hqne
    · rw [if_neg hall, zero_mul]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma mulVec_X {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.X q).mat.mulVec v x = v (Function.update x q (1 - x q)) := by
  change ∑ z : Bits n, onQubit q matX x z * v z = _
  rw [Finset.sum_eq_single (Function.update x q (1 - x q))]
  · simp only [onQubit, Matrix.of_apply]
    rw [if_pos (fun j hj => (Function.update_of_ne hj _ _).symm), Function.update_self]
    rcases fin2_cases (x q) with h | h <;> simp [h, matX]
  · intro z _ hzne
    simp only [onQubit, Matrix.of_apply]
    by_cases hall : ∀ j, j ≠ q → x j = z j
    · rw [if_pos hall]
      have hzq : z q ≠ 1 - x q := by
        intro h; apply hzne; funext j; by_cases hj : j = q
        · subst hj; simp [h]
        · rw [Function.update_of_ne hj]; exact (hall j hj).symm
      rcases fin2_cases (x q) with ha | ha <;> rcases fin2_cases (z q) with hb | hb
      · simp [matX, ha, hb]
      · exact absurd (by simp [ha, hb]) hzq
      · exact absurd (by simp [ha, hb]) hzq
      · simp [matX, ha, hb]
    · rw [if_neg hall, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mulVec_CNOT {n : ℕ} {c t : Fin n} (hct : c ≠ t) (v : Amp n) (x : Bits n) :
    (Gate.CNOT c t).mat.mulVec v x =
      v (if x c = 0 then x else Function.update x t (1 - x t)) := by
  change ∑ z : Bits n, controlled c t matX x z * v z = _
  by_cases hxc : x c = 0
  · rw [if_pos hxc, Finset.sum_eq_single x]
    · simp [controlled, hct, hxc]
    · intro z _ hzx; simp [controlled, hct, hxc, Ne.symm hzx]
    · intro h; exact absurd (Finset.mem_univ x) h
  · rw [if_neg hxc, Finset.sum_eq_single (Function.update x t (1 - x t))]
    · simp only [controlled, Matrix.of_apply, hct, ite_false, hxc]
      rw [if_pos (fun j hj => (Function.update_of_ne hj _ _).symm), Function.update_self]
      rcases fin2_cases (x t) with h | h <;> simp [h, matX]
    · intro z _ hzne
      simp only [controlled, Matrix.of_apply, hct, ite_false, hxc]
      by_cases hall : ∀ j, j ≠ t → x j = z j
      · rw [if_pos hall]
        have hzt : z t ≠ 1 - x t := by
          intro h; apply hzne; funext j; by_cases hj : j = t
          · subst hj; simp [h]
          · rw [Function.update_of_ne hj]; exact (hall j hj).symm
        rcases fin2_cases (x t) with ha | ha <;> rcases fin2_cases (z t) with hb | hb
        · simp [matX, ha, hb]
        · exact absurd (by simp [ha, hb]) hzt
        · exact absurd (by simp [ha, hb]) hzt
        · simp [matX, ha, hb]
      · rw [if_neg hall, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private def E0 : Circuit 6 :=
  [.H 0, .Sdg 0, .CNOT 0 1, .CNOT 0 2, .CNOT 0 3, .CNOT 0 4, .CNOT 0 5]
private def E1 : Circuit 6 :=
  [.H 0, .H 1, .H 2, .H 3, .H 4, .CNOT 0 5, .CNOT 1 5, .CNOT 2 5, .CNOT 3 5, .CNOT 4 5]
private def E2 : Circuit 6 :=
  E1 ++ [.S 0, .S 1, .S 2, .S 3, .S 4, .S 5]
private def O0 : Circuit 6 := E0 ++ [.X 0, .S 0]
private def O1 : Circuit 6 := E1 ++ [.X 0, .S 0]
private def O2 : Circuit 6 := E2 ++ [.X 0, .S 0]

private lemma E0_clifford : E0.IsClifford := by simp [Circuit.IsClifford, E0, Gate.isT]
private lemma E1_clifford : E1.IsClifford := by simp [Circuit.IsClifford, E1, Gate.isT]
private lemma E2_clifford : E2.IsClifford := by simp [Circuit.IsClifford, E2, E1, Gate.isT]
private lemma O0_clifford : O0.IsClifford := by simp [Circuit.IsClifford, O0, E0, Gate.isT]
private lemma O1_clifford : O1.IsClifford := by simp [Circuit.IsClifford, O1, E1, Gate.isT]
private lemma O2_clifford : O2.IsClifford := by simp [Circuit.IsClifford, O2, E2, E1, Gate.isT]

private lemma ket0_6 (y : Bits 6) :
    ket0 6 y = if y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0 then 1 else 0 := by
  unfold ket0
  have hiff : y = 0 ↔ y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0 := by
    constructor
    · intro h; subst h; simp
    · rintro ⟨a0, a1, a2, a3, a4, a5⟩; funext j; fin_cases j <;> simp [a0, a1, a2, a3, a4, a5]
  by_cases h : y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private lemma out_HSdg0 (x : Bits 6) :
    Circuit.out ([.H 0, .Sdg 0] : Circuit 6) x =
      (if x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0
       then (if x 0 = 0 then 1 else -Complex.I) else 0) / (Real.sqrt 2 : ℂ) := by
  have h : ([.H 0, .Sdg 0] : Circuit 6) = ([] ++ [.H 0]) ++ [.Sdg 0] := rfl
  rw [h, circuit_out_snoc, circuit_out_snoc, out_nil, mulVec_Sdg, mulVec_H, ket0_6, ket0_6]
  by_cases hr : x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0
  · rcases hr with ⟨h1, h2, h3, h4, h5⟩
    rcases fin2_cases (x 0) with h0 | h0 <;> (simp [h0, h1, h2, h3, h4, h5]; try ring)
  · simp [hr]

private lemma E0_out (x : Bits 6) :
    E0.out x =
      (if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 then 1
       else if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 1 ∧ x 4 = 1 ∧ x 5 = 1 then -Complex.I
       else 0) / (Real.sqrt 2 : ℂ) := by
  have h : E0 = ((((([.H 0, .Sdg 0] ++ [.CNOT 0 1]) ++ [.CNOT 0 2]) ++ [.CNOT 0 3]) ++ [.CNOT 0 4]) ++ [.CNOT 0 5]) := rfl
  rw [h, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc]
  rw [mulVec_CNOT (by decide), mulVec_CNOT (by decide), mulVec_CNOT (by decide),
    mulVec_CNOT (by decide), mulVec_CNOT (by decide), out_HSdg0]
  have hsub : ∀ a : Fin 2, 1 - a = 0 ↔ a = 1 := by intro a; fin_cases a <;> decide
  rcases fin2_cases (x 0) with h0 | h0
  · simp [h0]
  · have step : ∀ (y : Bits 6) (k : Fin 6), y 0 = 1 →
        (if y 0 = 0 then y else Function.update y k (1 - y k)) = Function.update y k (1 - y k) := by
      intro y k hy; rw [if_neg (by rw [hy]; decide)]
    have h0_5 : (Function.update x 5 (1 - x 5)) 0 = 1 := by rw [Function.update_of_ne (by decide), h0]
    have h0_4 : (Function.update (Function.update x 5 (1 - x 5)) 4 (1 - (Function.update x 5 (1 - x 5)) 4)) 0 = 1 := by
      rw [Function.update_of_ne (by decide), h0_5]
    have h0_3 : (Function.update (Function.update (Function.update x 5 (1 - x 5)) 4 (1 - (Function.update x 5 (1 - x 5)) 4)) 3
        (1 - (Function.update (Function.update x 5 (1 - x 5)) 4 (1 - (Function.update x 5 (1 - x 5)) 4)) 3)) 0 = 1 := by
      rw [Function.update_of_ne (by decide), h0_4]
    have h0_2 : (Function.update (Function.update (Function.update (Function.update x 5 (1 - x 5)) 4 (1 - (Function.update x 5 (1 - x 5)) 4)) 3
        (1 - (Function.update (Function.update x 5 (1 - x 5)) 4 (1 - (Function.update x 5 (1 - x 5)) 4)) 3)) 2
        (1 - (Function.update (Function.update (Function.update x 5 (1 - x 5)) 4 (1 - (Function.update x 5 (1 - x 5)) 4)) 3
        (1 - (Function.update (Function.update x 5 (1 - x 5)) 4 (1 - (Function.update x 5 (1 - x 5)) 4)) 3)) 2)) 0 = 1 := by
      rw [Function.update_of_ne (by decide), h0_3]
    rw [step x 5 h0, step _ 4 h0_5, step _ 3 h0_4, step _ 2 h0_3, step _ 1 h0_2]
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 6) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 6) ≠ 2),
      Function.update_of_ne (by decide : (0 : Fin 6) ≠ 3),
      Function.update_of_ne (by decide : (0 : Fin 6) ≠ 4),
      Function.update_of_ne (by decide : (0 : Fin 6) ≠ 5),
      Function.update_of_ne (by decide : (1 : Fin 6) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 6) ≠ 3),
      Function.update_of_ne (by decide : (1 : Fin 6) ≠ 4),
      Function.update_of_ne (by decide : (1 : Fin 6) ≠ 5),
      Function.update_of_ne (by decide : (2 : Fin 6) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 6) ≠ 3),
      Function.update_of_ne (by decide : (2 : Fin 6) ≠ 4),
      Function.update_of_ne (by decide : (2 : Fin 6) ≠ 5),
      Function.update_of_ne (by decide : (3 : Fin 6) ≠ 1),
      Function.update_of_ne (by decide : (3 : Fin 6) ≠ 2),
      Function.update_of_ne (by decide : (3 : Fin 6) ≠ 4),
      Function.update_of_ne (by decide : (3 : Fin 6) ≠ 5),
      Function.update_of_ne (by decide : (4 : Fin 6) ≠ 1),
      Function.update_of_ne (by decide : (4 : Fin 6) ≠ 2),
      Function.update_of_ne (by decide : (4 : Fin 6) ≠ 3),
      Function.update_of_ne (by decide : (4 : Fin 6) ≠ 5),
      Function.update_of_ne (by decide : (5 : Fin 6) ≠ 1),
      Function.update_of_ne (by decide : (5 : Fin 6) ≠ 2),
      Function.update_of_ne (by decide : (5 : Fin 6) ≠ 3),
      Function.update_of_ne (by decide : (5 : Fin 6) ≠ 4),
      h0, hsub, (by decide : (1 : Fin 2) ≠ 0), ite_false, ite_true, true_and, false_and]

private lemma out_H5 (x : Bits 6) :
    Circuit.out ([.H 0, .H 1, .H 2, .H 3, .H 4] : Circuit 6) x =
      (if x 5 = 0 then 1 else 0) / (Real.sqrt 2 : ℂ) ^ 5 := by
  have h1 : ∀ y : Bits 6, Circuit.out ([.H 0] : Circuit 6) y =
      (if y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0 then 1 else 0) / (Real.sqrt 2 : ℂ) := by
    intro y
    have : ([.H 0] : Circuit 6) = [] ++ [.H 0] := rfl
    rw [this, circuit_out_snoc, out_nil, mulVec_H, ket0_6, ket0_6]
    simp
  have h2 : ∀ y : Bits 6, Circuit.out ([.H 0, .H 1] : Circuit 6) y =
      (if y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0 then 1 else 0) / (Real.sqrt 2 : ℂ) ^ 2 := by
    intro y
    have : ([.H 0, .H 1] : Circuit 6) = [.H 0] ++ [.H 1] := rfl
    rw [this, circuit_out_snoc, mulVec_H, h1, h1]
    simp; split_ifs <;> ring
  have h3 : ∀ y : Bits 6, Circuit.out ([.H 0, .H 1, .H 2] : Circuit 6) y =
      (if y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0 then 1 else 0) / (Real.sqrt 2 : ℂ) ^ 3 := by
    intro y
    have : ([.H 0, .H 1, .H 2] : Circuit 6) = [.H 0, .H 1] ++ [.H 2] := rfl
    rw [this, circuit_out_snoc, mulVec_H, h2, h2]
    simp; split_ifs <;> ring
  have h4 : ∀ y : Bits 6, Circuit.out ([.H 0, .H 1, .H 2, .H 3] : Circuit 6) y =
      (if y 4 = 0 ∧ y 5 = 0 then 1 else 0) / (Real.sqrt 2 : ℂ) ^ 4 := by
    intro y
    have : ([.H 0, .H 1, .H 2, .H 3] : Circuit 6) = [.H 0, .H 1, .H 2] ++ [.H 3] := rfl
    rw [this, circuit_out_snoc, mulVec_H, h3, h3]
    simp; split_ifs <;> ring
  have h5 : ([.H 0, .H 1, .H 2, .H 3, .H 4] : Circuit 6) = [.H 0, .H 1, .H 2, .H 3] ++ [.H 4] := rfl
  rw [h5, circuit_out_snoc, mulVec_H, h4, h4]
  simp; split_ifs <;> ring

private lemma E1_out (x : Bits 6) :
    E1.out x = (if weight x % 2 = 0 then 1 else 0) / (Real.sqrt 2 : ℂ) ^ 5 := by
  have h : E1 = ((((([.H 0, .H 1, .H 2, .H 3, .H 4] ++ [.CNOT 0 5]) ++ [.CNOT 1 5]) ++ [.CNOT 2 5]) ++ [.CNOT 3 5]) ++ [.CNOT 4 5]) := rfl
  rw [h, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc]
  rw [mulVec_CNOT (by decide), mulVec_CNOT (by decide), mulVec_CNOT (by decide),
    mulVec_CNOT (by decide), mulVec_CNOT (by decide), out_H5]
  have hstep : ∀ (a b : Fin 2), (if a = 0 then b else 1 - b) = a + b := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hpar : ∀ (b0 b1 b2 b3 b4 b5 : Fin 2),
      ((b0 + b1 + b2 + b3 + b4 + b5 = (0 : Fin 2)) ↔
        ((b0 : ℕ) + (b1 : ℕ) + (b2 : ℕ) + (b3 : ℕ) + (b4 : ℕ) + (b5 : ℕ)) % 2 = 0) := by
    decide
  have hwt : weight x = (x 0 : ℕ) + (x 1 : ℕ) + (x 2 : ℕ) + (x 3 : ℕ) + (x 4 : ℕ) + (x 5 : ℕ) := by
    unfold weight
    rw [Fin.sum_univ_six]
  rw [hwt]
  congr 1
  have hupd : ∀ (y : Bits 6) (q : Fin 6), q ≠ 5 →
      (if y q = 0 then y else Function.update y 5 (1 - y 5)) =
        Function.update y 5 (y q + y 5) := by
    intro y q hq
    funext j
    by_cases hj : j = 5
    · subst hj; rw [Function.update_self]; split_ifs with hy
      · rw [hy, zero_add]
      · rw [Function.update_self]; exact (hstep (y q) (y 5)).symm ▸ by simp [hy]
    · rw [Function.update_of_ne hj]; split_ifs
      · rfl
      · exact Function.update_of_ne hj _ _
  rw [hupd x 4 (by decide),
    hupd _ 3 (by decide), hupd _ 2 (by decide), hupd _ 1 (by decide), hupd _ 0 (by decide)]
  simp only [Function.update_self,
    Function.update_of_ne (by decide : (3 : Fin 6) ≠ 5),
    Function.update_of_ne (by decide : (2 : Fin 6) ≠ 5),
    Function.update_of_ne (by decide : (1 : Fin 6) ≠ 5),
    Function.update_of_ne (by decide : (0 : Fin 6) ≠ 5)]
  have hsum : x 0 + (x 1 + (x 2 + (x 3 + (x 4 + x 5)))) = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := by abel
  rw [hsum]
  by_cases hp : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = 0
  · rw [if_pos hp, if_pos ((hpar (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)).mp hp)]
  · rw [if_neg hp, if_neg (fun h' => hp ((hpar (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)).mpr h'))]

private lemma E2_out (x : Bits 6) :
    E2.out x = Complex.I ^ weight x * E1.out x := by
  have h : E2 = (((((E1 ++ [.S 0]) ++ [.S 1]) ++ [.S 2]) ++ [.S 3]) ++ [.S 4]) ++ [.S 5] := rfl
  rw [h, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc,
    circuit_out_snoc, circuit_out_snoc, circuit_out_snoc]
  rw [mulVec_S, mulVec_S, mulVec_S, mulVec_S, mulVec_S, mulVec_S]
  have hI : ∀ a : Fin 2, (if a = 0 then (1 : ℂ) else Complex.I) = Complex.I ^ (a : ℕ) := by
    intro a; fin_cases a <;> simp
  simp only [hI]
  unfold weight
  rw [Fin.sum_univ_six, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

private lemma O_out (C : Circuit 6) (x : Bits 6) :
    (C ++ ([.X 0, .S 0] : Circuit 6)).out x =
      (if x 0 = 0 then 1 else Complex.I) * C.out (Function.update x 0 (1 - x 0)) := by
  have h : C ++ ([.X 0, .S 0] : Circuit 6) = (C ++ [.X 0]) ++ [.S 0] := by simp
  rw [h, circuit_out_snoc, circuit_out_snoc, mulVec_S, mulVec_X]

private noncomputable def c0 : ℂ := 1 / (2 * (Real.sqrt 2 : ℂ))
private noncomputable def c1 : ℂ := (-1 + Complex.I) / (2 * (Real.sqrt 2 : ℂ))
private noncomputable def c2 : ℂ := (-1 - Complex.I) / (2 * (Real.sqrt 2 : ℂ))

private lemma even_part_eq (x : Bits 6) :
    c0 * E0.out x + c1 * E1.out x + c2 * E2.out x =
      if weight x % 2 = 0 then magicT 6 x else 0 := by
  rw [E0_out, E2_out, E1_out]
  unfold c0 c1 c2 magicT
  have hwt_le : weight x ≤ 6 := by
    unfold weight; rw [Fin.sum_univ_six]
    have hle : ∀ i : Fin 6, (x i : ℕ) ≤ 1 := fun i => Nat.le_of_lt_succ (x i).isLt
    have := hle 0; have := hle 1; have := hle 2; have := hle 3; have := hle 4; have := hle 5
    omega
  have hzero_iff : (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0) ↔ weight x = 0 := by
    unfold weight; rw [Fin.sum_univ_six]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩; simp [h0, h1, h2, h3, h4, h5]
    · intro h
      have hle : ∀ i : Fin 6, (x i : ℕ) = 0 → x i = 0 := fun i hi => by ext; exact hi
      exact ⟨hle 0 (by omega), hle 1 (by omega), hle 2 (by omega),
             hle 3 (by omega), hle 4 (by omega), hle 5 (by omega)⟩
  have hone_iff : (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 1 ∧ x 4 = 1 ∧ x 5 = 1) ↔ weight x = 6 := by
    unfold weight; rw [Fin.sum_univ_six]
    have hle : ∀ i : Fin 6, (x i : ℕ) ≤ 1 := fun i => Nat.le_of_lt_succ (x i).isLt
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
    have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
    constructor
    · rintro ⟨a0, a1, a2, a3, a4, a5⟩; simp [a0, a1, a2, a3, a4, a5]
    · intro h
      have heq1 : ∀ i : Fin 6, (x i : ℕ) = 1 → x i = 1 := fun i hi => by ext; exact hi
      exact ⟨heq1 0 (by omega), heq1 1 (by omega), heq1 2 (by omega),
             heq1 3 (by omega), heq1 4 (by omega), heq1 5 (by omega)⟩
  have h0eq : (if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 then (1 : ℂ)
      else if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 1 ∧ x 4 = 1 ∧ x 5 = 1 then -Complex.I else 0) =
      (if weight x = 0 then 1 else if weight x = 6 then -Complex.I else 0) := by
    by_cases h0 : weight x = 0
    · rw [if_pos (hzero_iff.mpr h0), if_pos h0]
    · rw [if_neg (fun h => h0 (hzero_iff.mp h)), if_neg h0]
      by_cases h6 : weight x = 6
      · rw [if_pos (hone_iff.mpr h6), if_pos h6]
      · rw [if_neg (fun h => h6 (hone_iff.mp h)), if_neg h6]
  rw [h0eq]
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := sqrt2_sq
  have hs4 : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
    calc (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hs2]; norm_num
  have hs6 : (Real.sqrt 2 : ℂ) ^ 6 = 8 := by
    calc (Real.sqrt 2 : ℂ) ^ 6 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 3 := by ring
      _ = 8 := by rw [hs2]; norm_num
  have hsne : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt2_ne_zero
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  have hI6 : Complex.I ^ 6 = -1 := by
    calc Complex.I ^ 6 = Complex.I ^ 4 * Complex.I ^ 2 := by ring
      _ = -1 := by rw [hI4, Complex.I_sq]; norm_num
  have hom2 : omega ^ 2 = Complex.I := omega_sq
  have hom4 : omega ^ 4 = -1 := by
    calc omega ^ 4 = (omega ^ 2) ^ 2 := by ring
      _ = Complex.I ^ 2 := by rw [hom2]
      _ = -1 := Complex.I_sq
  have hom6 : omega ^ 6 = -Complex.I := by
    calc omega ^ 6 = omega ^ 4 * omega ^ 2 := by ring
      _ = (-1) * Complex.I := by rw [hom4, hom2]
      _ = -Complex.I := by ring
  have hcases : weight x = 0 ∨ weight x = 1 ∨ weight x = 2 ∨ weight x = 3 ∨
      weight x = 4 ∨ weight x = 5 ∨ weight x = 6 := by omega
  rcases hcases with hw | hw | hw | hw | hw | hw | hw
  all_goals
    rw [hw]
    try simp only [pow_zero, hom2, hom4, hom6]
    try norm_num
    try (field_simp [hsne]; ring_nf; simp only [Complex.I_sq, hI4, hI6, hs2, hs4, hs6]; ring)
    try ring

private lemma weight_flip0 (x : Bits 6) :
    (x 0 = 0 → weight (Function.update x 0 (1 - x 0)) = weight x + 1) ∧
    (x 0 = 1 → weight x = weight (Function.update x 0 (1 - x 0)) + 1) := by
  unfold weight
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [Function.update_self, Function.update_of_ne,
    (by decide : (1 : Fin 6) ≠ 0), (by decide : (2 : Fin 6) ≠ 0),
    (by decide : (3 : Fin 6) ≠ 0), (by decide : (4 : Fin 6) ≠ 0),
    (by decide : (5 : Fin 6) ≠ 0)]
  constructor
  · intro h0; simp [h0]; omega
  · intro h1; simp [h1]; omega

private lemma odd_part_eq (x : Bits 6) :
    (star omega * c0) * O0.out x + (star omega * c1) * O1.out x + (star omega * c2) * O2.out x =
      if weight x % 2 = 1 then magicT 6 x else 0 := by
  unfold O0 O1 O2
  rw [O_out, O_out, O_out]
  set x' := Function.update x 0 (1 - x 0)
  have hfac :
      (star omega * c0) * ((if x 0 = 0 then 1 else Complex.I) * E0.out x') +
      (star omega * c1) * ((if x 0 = 0 then 1 else Complex.I) * E1.out x') +
      (star omega * c2) * ((if x 0 = 0 then 1 else Complex.I) * E2.out x') =
      star omega * (if x 0 = 0 then 1 else Complex.I) *
        (c0 * E0.out x' + c1 * E1.out x' + c2 * E2.out x') := by ring
  rw [hfac, even_part_eq x']
  rcases fin2_cases (x 0) with h0 | h1
  · have hw : weight x' = weight x + 1 := (weight_flip0 x).1 h0
    rw [if_pos h0, mul_one, hw]
    by_cases hp : weight x % 2 = 1
    · have hp' : (weight x + 1) % 2 = 0 := by omega
      rw [if_pos hp', if_pos hp]
      unfold magicT
      rw [hw, pow_succ]
      have hmul : star omega * (omega ^ weight x * omega / (Real.sqrt 2 : ℂ) ^ 6) =
          (star omega * omega) * (omega ^ weight x / (Real.sqrt 2 : ℂ) ^ 6) := by ring
      rw [hmul, star_omega_mul_omega, one_mul]
    · have hp' : (weight x + 1) % 2 ≠ 0 := by omega
      rw [if_neg hp', if_neg hp, mul_zero]
  · have hw : weight x = weight x' + 1 := (weight_flip0 x).2 h1
    rw [if_neg (by rw [h1]; decide)]
    by_cases hp : weight x % 2 = 1
    · have hp' : weight x' % 2 = 0 := by omega
      rw [if_pos hp', if_pos hp]
      unfold magicT
      rw [hw, pow_succ omega]
      have hmul : star omega * Complex.I * (omega ^ weight x' / (Real.sqrt 2 : ℂ) ^ 6) =
          (star omega * Complex.I) * omega ^ weight x' / (Real.sqrt 2 : ℂ) ^ 6 := by ring
      rw [hmul, star_omega_mul_I]
      ring
    · have hp' : weight x' % 2 ≠ 0 := by omega
      rw [if_neg hp', if_neg hp, mul_zero]

private theorem magicT_6_rank : StabRankLE (magicT 6) 6 := by
  refine ⟨![c0, c1, c2, star omega * c0, star omega * c1, star omega * c2],
          ![E0.out, E1.out, E2.out, O0.out, O1.out, O2.out], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨E0, E0_clifford, rfl⟩
    · exact ⟨E1, E1_clifford, rfl⟩
    · exact ⟨E2, E2_clifford, rfl⟩
    · exact ⟨O0, O0_clifford, rfl⟩
    · exact ⟨O1, O1_clifford, rfl⟩
    · exact ⟨O2, O2_clifford, rfl⟩
  · funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six]
    change magicT 6 x =
      c0 * E0.out x + c1 * E1.out x + c2 * E2.out x +
      (star omega * c0) * O0.out x + (star omega * c1) * O1.out x + (star omega * c2) * O2.out x
    have hgrp :
        c0 * E0.out x + c1 * E1.out x + c2 * E2.out x +
        (star omega * c0) * O0.out x + (star omega * c1) * O1.out x + (star omega * c2) * O2.out x =
        (c0 * E0.out x + c1 * E1.out x + c2 * E2.out x) +
        ((star omega * c0) * O0.out x + (star omega * c1) * O1.out x + (star omega * c2) * O2.out x) := by
      ring
    rw [hgrp, even_part_eq, odd_part_eq]
    by_cases hp : weight x % 2 = 0
    · have hp1 : weight x % 2 ≠ 1 := by omega
      simp [hp, hp1]
    · have hp1 : weight x % 2 = 1 := by omega
      simp [hp, hp1]

private lemma magicT_zero_eq : magicT 0 = ket0 0 := by
  funext x
  have hx : x = 0 := Subsingleton.elim x 0
  subst hx
  simp [magicT, weight, ket0]

private lemma magicT_zero_rank : StabRankLE (magicT 0) 1 := by
  refine ⟨fun _ => 1, fun _ => ket0 0, ?_, ?_⟩
  · intro _
    exact ⟨[], (fun _ hg => by cases hg), (out_nil (n := 0)).symm⟩
  · rw [magicT_zero_eq]
    simp

private lemma weight_add {n m : ℕ} (x : Bits (n + m)) :
    weight x = weight (x ∘ Fin.castAdd m) + weight (x ∘ Fin.natAdd n) := by
  unfold weight
  rw [Fin.sum_univ_add]
  rfl

private lemma magicT_add (n m : ℕ) :
    magicT (n + m) = tensor (blocks n m) (magicT n) (magicT m) := by
  funext x
  simp only [magicT, tensor, blocks, weight_add, pow_add, div_mul_div_comm]

private theorem main_proof : ∀ k : ℕ, StabRankLE (magicT (6 * k)) (6 ^ k) := by
  intro k
  induction k with
  | zero => exact magicT_zero_rank
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ, magicT_add (6 * k) 6]
    exact rank_tensor (blocks (6 * k) 6) (6 ^ k) 6 (magicT (6 * k)) (magicT 6) ih magicT_6_rank

end PEqualBQP.Outside.L_sim_27.S18

namespace PEqualBQP.Outside.L_sim_27.S1

-- Evaluate a two-qubit matrix product in the order 00, 01, 10, 11.
private lemma sum_four (f : Bits 2 → ℂ) :
    (∑ z, f z) = (f ![0, 0] + f ![0, 1]) + (f ![1, 0] + f ![1, 1]) := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm f, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

-- Only the first column is needed because both circuits start in |00⟩.
private lemma bell_column (a b : Fin 2) :
    ((Gate.CNOT 0 1 : Gate 2).mat * (Gate.H 0 : Gate 2).mat : Op 2) ![a, b] 0 =
      if a = b then 1 / (Real.sqrt 2 : ℂ) else 0 := by
  rw [Matrix.mul_apply, sum_four]
  fin_cases a <;> fin_cases b <;>
    simp [Gate.mat, controlled, onQubit, matX, matH, funext_iff, Fin.forall_fin_two]

private lemma after_bell (g : Gate 2) (x : Bits 2) :
    Circuit.out [.H 0, .CNOT 0 1, g] x =
      (g.mat x ![0, 0] + g.mat x ![1, 1]) / (Real.sqrt 2 : ℂ) := by
  have col (U : Op 2) : U.mulVec (ket0 2) x = U x 0 := by
    simp [Matrix.mulVec, dotProduct, ket0, mul_ite]
  rw [Circuit.out, col]
  simp only [Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one]
  rw [Matrix.mul_apply, sum_four]
  simp [bell_column, div_eq_mul_inv, add_mul]

private lemma phase_sq : omega ^ 2 = Complex.I := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [omega, div_pow, h, add_sq, Complex.I_sq]
  ring

-- S on qubit 0 supplies the even-sector phase. X on qubit 0 produces
-- the odd sector. This is the parity decomposition from the unit sketch.
def branch (j : Fin 2) : Circuit 2 :=
  [.H 0, .CNOT 0 1, if j = 0 then .S 0 else .X 0]

theorem stabilizer (j : Fin 2) : IsStabilizerState (branch j).out := by
  refine ⟨branch j, ?_, rfl⟩
  fin_cases j <;> simp [branch, Circuit.IsClifford, Gate.isT]

theorem expansion :
    magicT 2 = ∑ j : Fin 2, (omega ^ (j : ℕ) / (Real.sqrt 2 : ℂ)) • (branch j).out := by
  rw [Fin.sum_univ_two]
  funext x
  simp only [magicT, weight, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, branch, after_bell]
  simp [Gate.mat, onQubit, Fin.forall_fin_two]
  generalize x 0 = a
  generalize x 1 = b
  fin_cases a <;> fin_cases b <;>
    norm_num [matS, matX, phase_sq, div_eq_mul_inv] <;> ring


theorem rank2 : StabRankLE (magicT 2) 2 :=
  ⟨fun j => omega ^ (j : ℕ) / (Real.sqrt 2 : ℂ), fun j => (branch j).out, stabilizer, expansion⟩

end PEqualBQP.Outside.L_sim_27.S1

namespace PEqualBQP.Outside.L_sim_27.S2

open PEqualBQP

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma sqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h; have hs := sqrt2_sq; rw [h] at hs; norm_num at hs

private lemma omega_sq : omega ^ 2 = Complex.I := by
  unfold omega
  rw [div_pow, sqrt2_sq]
  have h1 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    ring_nf
    simp [Complex.I_sq]
  rw [h1]
  ring

private lemma foldl_mul_right {n : ℕ} (C : Circuit n) (M : Op n) :
    C.foldl (fun U g => g.mat * U) M = Circuit.mat C * M := by
  induction C generalizing M with
  | nil => simp [Circuit.mat]
  | cons g C ih =>
    simp only [Circuit.mat, List.foldl_cons, mul_one]
    rw [ih (g.mat * M), ih g.mat, Matrix.mul_assoc]

private lemma circuit_out_snoc {n : ℕ} (C : Circuit n) (g : Gate n) :
    Circuit.out (C ++ [g]) = g.mat.mulVec (Circuit.out C) := by
  unfold Circuit.out
  have hmat : Circuit.mat (C ++ [g]) = g.mat * Circuit.mat C := by
    simp only [Circuit.mat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hmat, ← Matrix.mulVec_mulVec]

private lemma sum_bits_eq_update {n : ℕ} (q : Fin n) (x : Bits n)
    (f : Bits n → ℂ)
    (hf : ∀ z, (¬ ∀ j, j ≠ q → z j = x j) → f z = 0) :
    ∑ z : Bits n, f z =
      f (Function.update x q 0) + f (Function.update x q 1) := by
  have hne : Function.update x q 0 ≠ Function.update x q 1 := by
    intro h; have hq := congrFun h q; simp at hq
  rw [← Finset.sum_subset (Finset.subset_univ
    ({Function.update x q 0, Function.update x q 1} : Finset (Bits n)))]
  · rw [Finset.sum_pair hne]
  · intro z _ hz
    apply hf; intro hall; apply hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases fin2_cases (z q) with h | h
    · left; funext j; by_cases hj : j = q
      · subst hj; simpa using h
      · rw [Function.update_of_ne hj]; exact hall j hj
    · right; funext j; by_cases hj : j = q
      · subst hj; simpa using h
      · rw [Function.update_of_ne hj]; exact hall j hj

private lemma mulVec_H {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.H q).mat.mulVec v x =
      (v (Function.update x q 0) +
        (if x q = 0 then 1 else -1) * v (Function.update x q 1)) / (Real.sqrt 2 : ℂ) := by
  change ∑ z : Bits n, onQubit q matH x z * v z = _
  rw [sum_bits_eq_update q x]
  · have h0 : ∀ j, j ≠ q → x j = Function.update x q 0 j :=
      fun j hj => (Function.update_of_ne hj _ _).symm
    have h1 : ∀ j, j ≠ q → x j = Function.update x q 1 j :=
      fun j hj => (Function.update_of_ne hj _ _).symm
    simp only [onQubit, Matrix.of_apply, Function.update_self]
    rw [if_pos h0, if_pos h1]
    rcases fin2_cases (x q) with hq | hq <;> simp [hq, matH] <;> ring
  · intro z hz
    have hxz : ¬ ∀ j, j ≠ q → x j = z j := fun h => hz fun j hj => (h j hj).symm
    simp only [onQubit, Matrix.of_apply]
    rw [if_neg hxz, zero_mul]

private lemma mulVec_S {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.S q).mat.mulVec v x = (if x q = 0 then 1 else Complex.I) * v x := by
  change ∑ z : Bits n, onQubit q matS x z * v z = _
  rw [Finset.sum_eq_single x]
  · simp only [onQubit, Matrix.of_apply, implies_true, ite_true]
    rcases fin2_cases (x q) with hq | hq <;> simp [hq, matS]
  · intro z _ hzx
    simp only [onQubit, Matrix.of_apply]
    by_cases hall : ∀ j, j ≠ q → x j = z j
    · rw [if_pos hall]
      have hqne : x q ≠ z q := by
        intro hq; apply hzx; funext j; by_cases hj : j = q
        · subst hj; exact hq.symm
        · exact (hall j hj).symm
      rcases fin2_cases (x q) with ha | ha <;> rcases fin2_cases (z q) with hb | hb
      · exact absurd (ha.trans hb.symm) hqne
      · simp [matS, ha, hb]
      · simp [matS, ha, hb]
      · exact absurd (ha.trans hb.symm) hqne
    · rw [if_neg hall, zero_mul]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma mulVec_CNOT {n : ℕ} {c t : Fin n} (hct : c ≠ t) (v : Amp n) (x : Bits n) :
    (Gate.CNOT c t).mat.mulVec v x =
      v (if x c = 0 then x else Function.update x t (1 - x t)) := by
  change ∑ z : Bits n, controlled c t matX x z * v z = _
  by_cases hxc : x c = 0
  · rw [if_pos hxc, Finset.sum_eq_single x]
    · simp [controlled, hct, hxc]
    · intro z _ hzx; simp [controlled, hct, hxc, Ne.symm hzx]
    · intro h; exact absurd (Finset.mem_univ x) h
  · rw [if_neg hxc, Finset.sum_eq_single (Function.update x t (1 - x t))]
    · simp only [controlled, Matrix.of_apply, hct, ite_false, hxc]
      rw [if_pos (fun j hj => (Function.update_of_ne hj _ _).symm), Function.update_self]
      rcases fin2_cases (x t) with h | h <;> simp [h, matX]
    · intro z _ hzne
      simp only [controlled, Matrix.of_apply, hct, ite_false, hxc]
      by_cases hall : ∀ j, j ≠ t → x j = z j
      · rw [if_pos hall]
        have hzt : z t ≠ 1 - x t := by
          intro h; apply hzne; funext j; by_cases hj : j = t
          · subst hj; simp [h]
          · rw [Function.update_of_ne hj]; exact (hall j hj).symm
        rcases fin2_cases (x t) with ha | ha <;> rcases fin2_cases (z t) with hb | hb
        · simp [matX, ha, hb]
        · exact absurd (by simp [ha, hb]) hzt
        · exact absurd (by simp [ha, hb]) hzt
        · simp [matX, ha, hb]
      · rw [if_neg hall, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma mulVec_CZ {n : ℕ} {c t : Fin n} (hct : c ≠ t) (v : Amp n) (x : Bits n) :
    (Gate.CZ c t).mat.mulVec v x =
      (if x c = 1 ∧ x t = 1 then (-1 : ℂ) else 1) * v x := by
  change ∑ z : Bits n, controlled c t matZ x z * v z = _
  rw [Finset.sum_eq_single x]
  · simp only [controlled, Matrix.of_apply, hct, ite_false]
    rcases fin2_cases (x c) with hc | hc <;> rcases fin2_cases (x t) with ht | ht
    · simp [hc, ht]
    · simp [hc, ht]
    · simp [hc, ht, matZ]
    · simp [hc, ht, matZ]
  · intro z _ hzx
    simp only [controlled, Matrix.of_apply, hct, ite_false]
    by_cases hxc : x c = 0
    · simp [hxc, Ne.symm hzx]
    · rw [if_neg hxc]
      by_cases hall : ∀ j, j ≠ t → x j = z j
      · rw [if_pos hall]
        have htne : x t ≠ z t := by
          intro h; apply hzx; funext j; by_cases hj : j = t
          · subst hj; exact h.symm
          · exact (hall j hj).symm
        rcases fin2_cases (x t) with ha | ha <;> rcases fin2_cases (z t) with hb | hb
        · exact absurd (ha.trans hb.symm) htne
        · simp [matZ, ha, hb]
        · simp [matZ, ha, hb]
        · exact absurd (ha.trans hb.symm) htne
      · rw [if_neg hall, zero_mul]
  · intro h; exact absurd (Finset.mem_univ x) h

private def C0 : Circuit 3 := [.H 0, .CNOT 0 1, .CNOT 0 2]
private def C1 : Circuit 3 := [.H 0, .H 1, .H 2, .S 0, .S 1, .S 2]
private def C2 : Circuit 3 := [.H 0, .H 1, .H 2, .CZ 0 1, .CZ 0 2, .CZ 1 2, .S 0, .S 1, .S 2]

private lemma C0_clifford : C0.IsClifford := by simp [Circuit.IsClifford, C0, Gate.isT]
private lemma C1_clifford : C1.IsClifford := by simp [Circuit.IsClifford, C1, Gate.isT]
private lemma C2_clifford : C2.IsClifford := by simp [Circuit.IsClifford, C2, Gate.isT]

private lemma ket0_3 (y : Bits 3) :
    ket0 3 y = if y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 then 1 else 0 := by
  unfold ket0
  have hiff : y = 0 ↔ y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 := by
    constructor
    · intro h; subst h; simp
    · rintro ⟨a0, a1, a2⟩; funext j; fin_cases j <;> simp [a0, a1, a2]
  by_cases h : y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private lemma out_nil {n : ℕ} : Circuit.out ([] : Circuit n) = ket0 n := by
  simp [Circuit.out, Circuit.mat]

private lemma C0_out (x : Bits 3) :
    C0.out x = (if (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) ∨ (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1) then 1 else 0) /
      (Real.sqrt 2 : ℂ) := by
  have h : C0 = (([] ++ [.H 0]) ++ [.CNOT 0 1]) ++ [.CNOT 0 2] := rfl
  rw [h, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc, out_nil]
  rw [mulVec_CNOT (by decide), mulVec_CNOT (by decide), mulVec_H, ket0_3, ket0_3]
  rcases fin2_cases (x 0) with h0 | h0 <;>
    rcases fin2_cases (x 1) with h1 | h1 <;>
    rcases fin2_cases (x 2) with h2 | h2 <;>
    simp [h0, h1, h2]

private lemma out_HHH (x : Bits 3) :
    Circuit.out ([.H 0, .H 1, .H 2] : Circuit 3) x = 1 / (Real.sqrt 2 : ℂ) ^ 3 := by
  have h1 : ∀ y : Bits 3, Circuit.out ([.H 0] : Circuit 3) y =
      (if y 1 = 0 ∧ y 2 = 0 then 1 else 0) / (Real.sqrt 2 : ℂ) := by
    intro y
    have : ([.H 0] : Circuit 3) = [] ++ [.H 0] := rfl
    rw [this, circuit_out_snoc, out_nil, mulVec_H, ket0_3, ket0_3]
    simp
  have h2 : ∀ y : Bits 3, Circuit.out ([.H 0, .H 1] : Circuit 3) y =
      (if y 2 = 0 then 1 else 0) / (Real.sqrt 2 : ℂ) ^ 2 := by
    intro y
    have : ([.H 0, .H 1] : Circuit 3) = [.H 0] ++ [.H 1] := rfl
    rw [this, circuit_out_snoc, mulVec_H, h1, h1]
    simp; split_ifs <;> ring
  have h3 : ([.H 0, .H 1, .H 2] : Circuit 3) = [.H 0, .H 1] ++ [.H 2] := rfl
  rw [h3, circuit_out_snoc, mulVec_H, h2, h2]
  simp; ring

private lemma C1_out (x : Bits 3) :
    C1.out x =
      (if x 2 = 0 then 1 else Complex.I) *
      ((if x 1 = 0 then 1 else Complex.I) *
       ((if x 0 = 0 then 1 else Complex.I) * (1 / (Real.sqrt 2 : ℂ) ^ 3))) := by
  have h : C1 = ((([.H 0, .H 1, .H 2] ++ [.S 0]) ++ [.S 1]) ++ [.S 2]) := rfl
  rw [h, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc]
  rw [mulVec_S, mulVec_S, mulVec_S, out_HHH]

private lemma C2_out (x : Bits 3) :
    C2.out x =
      (if x 2 = 0 then 1 else Complex.I) *
      ((if x 1 = 0 then 1 else Complex.I) *
       ((if x 0 = 0 then 1 else Complex.I) *
        ((if x 1 = 1 ∧ x 2 = 1 then (-1 : ℂ) else 1) *
         ((if x 0 = 1 ∧ x 2 = 1 then (-1 : ℂ) else 1) *
          ((if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) * (1 / (Real.sqrt 2 : ℂ) ^ 3)))))) := by
  have h : C2 = (((((([.H 0, .H 1, .H 2] ++ [.CZ 0 1]) ++ [.CZ 0 2]) ++ [.CZ 1 2]) ++ [.S 0]) ++ [.S 1]) ++ [.S 2]) := rfl
  rw [h, circuit_out_snoc, circuit_out_snoc, circuit_out_snoc,
    circuit_out_snoc, circuit_out_snoc, circuit_out_snoc]
  rw [mulVec_S, mulVec_S, mulVec_S, mulVec_CZ (by decide), mulVec_CZ (by decide), mulVec_CZ (by decide), out_HHH]


theorem rank3 : PEqualBQP.StabRankLE (PEqualBQP.magicT 3) 3 := by
  refine ⟨![((1 + Complex.I * PEqualBQP.omega) / 2),
            ((-Complex.I - Complex.I * PEqualBQP.omega) / 2),
            ((Complex.I - Complex.I * PEqualBQP.omega) / 2)],
          ![PEqualBQP.Outside.L_sim_27.S2.C0.out,
            PEqualBQP.Outside.L_sim_27.S2.C1.out,
            PEqualBQP.Outside.L_sim_27.S2.C2.out], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨PEqualBQP.Outside.L_sim_27.S2.C0, PEqualBQP.Outside.L_sim_27.S2.C0_clifford, rfl⟩
    · exact ⟨PEqualBQP.Outside.L_sim_27.S2.C1, PEqualBQP.Outside.L_sim_27.S2.C1_clifford, rfl⟩
    · exact ⟨PEqualBQP.Outside.L_sim_27.S2.C2, PEqualBQP.Outside.L_sim_27.S2.C2_clifford, rfl⟩
  · funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [PEqualBQP.Outside.L_sim_27.S2.C0_out, PEqualBQP.Outside.L_sim_27.S2.C1_out,
      PEqualBQP.Outside.L_sim_27.S2.C2_out]
    unfold PEqualBQP.magicT PEqualBQP.weight
    rw [Fin.sum_univ_three]
    have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := PEqualBQP.Outside.L_sim_27.S2.sqrt2_sq
    have hsne : (Real.sqrt 2 : ℂ) ≠ 0 := PEqualBQP.Outside.L_sim_27.S2.sqrt2_ne_zero
    have hom2 : PEqualBQP.omega ^ 2 = Complex.I := PEqualBQP.Outside.L_sim_27.S2.omega_sq
    have hom3 : PEqualBQP.omega ^ 3 = Complex.I * PEqualBQP.omega := by
      calc PEqualBQP.omega ^ 3 = PEqualBQP.omega ^ 2 * PEqualBQP.omega := by ring
        _ = Complex.I * PEqualBQP.omega := by rw [hom2]
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num
    rcases PEqualBQP.Outside.L_sim_27.S2.fin2_cases (x 0) with h0 | h0 <;>
      rcases PEqualBQP.Outside.L_sim_27.S2.fin2_cases (x 1) with h1 | h1 <;>
      rcases PEqualBQP.Outside.L_sim_27.S2.fin2_cases (x 2) with h2 | h2
    all_goals
      simp only [h0, h1, h2, Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.add_zero,
        ite_true, ite_false, and_self, and_true, true_and, and_false, false_and,
        or_true, true_or, or_false, false_or, zero_div, mul_zero, zero_mul, add_zero, zero_add,
        one_mul, mul_one, pow_zero, pow_one, hom2, hom3]
      try norm_num
      try (field_simp [hsne]; ring_nf; simp only [Complex.I_sq, hI4, hs2]; ring)
      try ring

end PEqualBQP.Outside.L_sim_27.S2

namespace PEqualBQP.Outside.L_sim_27
open PEqualBQP

theorem rank0 : StabRankLE (magicT 0) 1 := S18.magicT_zero_rank

theorem magicT_one_eq (x : Bits 1) :
    magicT 1 x = (1 / (Real.sqrt 2 : ℂ)) * Circuit.out ([] : Circuit 1) x +
      (omega / (Real.sqrt 2 : ℂ)) * Circuit.out ([Gate.X 0] : Circuit 1) x := by
  have hX : Circuit.out ([Gate.X 0] : Circuit 1) = (Gate.X 0).mat.mulVec (ket0 1) := by
    have := S18.circuit_out_snoc ([] : Circuit 1) (Gate.X 0)
    rw [S18.out_nil] at this
    exact this
  rw [hX, S18.mulVec_X, S18.out_nil]
  have hx : x = fun _ => x 0 := funext (fun i => by fin_cases i; rfl)
  rcases S18.fin2_cases (x 0) with h | h
  · rw [hx, h]
    simp [magicT, weight, ket0, funext_iff, Function.update]
  · rw [hx, h]
    simp [magicT, weight, ket0, funext_iff, Function.update]

theorem rank1 : StabRankLE (magicT 1) 2 := by
  refine ⟨![1 / (Real.sqrt 2 : ℂ), omega / (Real.sqrt 2 : ℂ)],
    ![Circuit.out ([] : Circuit 1), Circuit.out ([Gate.X 0] : Circuit 1)], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨[], (fun _ hg => by cases hg), rfl⟩
    · exact ⟨[Gate.X 0], (by simp [Circuit.IsClifford, Gate.isT]), rfl⟩
  · funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    exact magicT_one_eq x

theorem rank4 : StabRankLE (magicT 4) 4 := by
  have h := S18.rank_tensor (S18.blocks 2 2) 2 2 (magicT 2) (magicT 2) S1.rank2 S1.rank2
  rw [← S18.magicT_add] at h
  exact h

theorem rank5 : StabRankLE (magicT 5) 6 := by
  have h := S18.rank_tensor (S18.blocks 3 2) 3 2 (magicT 3) (magicT 2) S2.rank3 S1.rank2
  rw [← S18.magicT_add] at h
  exact h

theorem rem (r : ℕ) (hr : r < 6) : StabRankLE (magicT r)
    (if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 2 else if r = 3 then 3
      else if r = 4 then 4 else 6) := by
  interval_cases r
  · exact rank0
  · exact rank1
  · exact S1.rank2
  · exact S2.rank3
  · exact rank4
  · exact rank5

theorem transport {a b k : ℕ} (e : a = b) (h : StabRankLE (magicT a) k) :
    StabRankLE (magicT b) k := by
  subst e; exact h

theorem main (n : ℕ) : StabRankLE (magicT n) (6 ^ (n / 6) * (if n % 6 = 0 then 1 else if n % 6 = 1 then 2 else if n % 6 = 2 then 2 else if n % 6 = 3 then 3 else if n % 6 = 4 then 4 else 6)) := by
  have h := S18.rank_tensor (S18.blocks (6 * (n / 6)) (n % 6)) _ _ _ _
    (S18.main_proof (n / 6)) (rem (n % 6) (Nat.mod_lt _ (by norm_num)))
  rw [← S18.magicT_add] at h
  exact transport (Nat.div_add_mod n 6) h

end PEqualBQP.Outside.L_sim_27

theorem PEqualBQP.Outside.L_sim_27 : ∀ n : ℕ, PEqualBQP.StabRankLE (PEqualBQP.magicT n) (6 ^ (n / 6) * (if n % 6 = 0 then 1 else if n % 6 = 1 then 2 else if n % 6 = 2 then 2 else if n % 6 = 3 then 3 else if n % 6 = 4 then 4 else 6)) :=
  PEqualBQP.Outside.L_sim_27.main
