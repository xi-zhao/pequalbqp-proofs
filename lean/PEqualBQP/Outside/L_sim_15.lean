import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sim_15

open PEqualBQP

private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma inv_sqrt2_mul :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← sq, sqrt2_sq, one_div]

private lemma matH_mul_self : matH * matH = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matH, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [inv_sqrt2_mul]; norm_num
  · ring
  · ring
  · have hneg : -1 / (Real.sqrt 2 : ℂ) * (-1 / (Real.sqrt 2 : ℂ)) =
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by ring
    rw [hneg, inv_sqrt2_mul]; norm_num

private lemma matSdg_mul_matS : matSdg * matS = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matS, matSdg, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matS_mul_matSdg : matS * matSdg = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matS, matSdg, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matX_mul_self : matX * matX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matX, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matZ_mul_self : matZ * matZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sum_bits_eq_update {n : ℕ} (q : Fin n) (x : Bits n) (f : Bits n → ℂ)
    (hf : ∀ z, (¬ ∀ j, j ≠ q → z j = x j) → f z = 0) :
    ∑ z : Bits n, f z = f (Function.update x q 0) + f (Function.update x q 1) := by
  have hne : Function.update x q 0 ≠ Function.update x q 1 := by
    intro h
    have hq := congrFun h q
    simp at hq
  rw [← Finset.sum_subset (Finset.subset_univ ({Function.update x q 0, Function.update x q 1} : Finset (Bits n)))]
  · exact Finset.sum_pair hne
  · intro z _ hznot
    apply hf z
    intro hz
    have hzeq : z = Function.update x q (z q) := by
      funext j
      by_cases hj : j = q
      · subst hj; simp
      · simp [hj, hz j hj]
    have hzq : z q = 0 ∨ z q = 1 := by
      rcases z q with ⟨v, hv⟩
      match v with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
    rcases hzq with h0 | h1
    · rw [h0] at hzeq; exact hznot (by rw [hzeq]; simp)
    · rw [h1] at hzeq; exact hznot (by rw [hzeq]; simp)

private lemma onQubit_mul {n : ℕ} (q : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit q A * onQubit q B = onQubit q (A * B) := by
  ext x y
  simp only [Matrix.mul_apply]
  by_cases hxy : ∀ j, j ≠ q → x j = y j
  · rw [sum_bits_eq_update q x]
    · have hx0 : ∀ j, j ≠ q → x j = Function.update x q 0 j := fun j hj => by simp [hj]
      have hx1 : ∀ j, j ≠ q → x j = Function.update x q 1 j := fun j hj => by simp [hj]
      have hy0 : ∀ j, j ≠ q → Function.update x q 0 j = y j := fun j hj => by simp [hj, hxy j hj]
      have hy1 : ∀ j, j ≠ q → Function.update x q 1 j = y j := fun j hj => by simp [hj, hxy j hj]
      simp only [onQubit, Matrix.of_apply, Function.update_self, Matrix.mul_apply, Fin.sum_univ_two]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx0), ite_eq_left_of_eq_true _ _ (eq_true hy0),
          ite_eq_left_of_eq_true _ _ (eq_true hx1), ite_eq_left_of_eq_true _ _ (eq_true hy1),
          ite_eq_left_of_eq_true _ _ (eq_true hxy)]
    · intro z hz
      have hxz : ¬ ∀ j, j ≠ q → x j = z j := fun h => hz fun j hj => (h j hj).symm
      simp [onQubit, hxz]
  · simp only [onQubit, Matrix.of_apply, hxy, ite_false]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hxz : ∀ j, j ≠ q → x j = z j
    · have hzy : ¬ ∀ j, j ≠ q → z j = y j := fun h =>
        hxy (fun j hj => (hxz j hj).trans (h j hj))
      simp [hzy]
    · simp [hxz]

private lemma onQubit_one {n : ℕ} (q : Fin n) : onQubit q 1 = (1 : Op n) := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ite_false]
    by_cases hall : ∀ j, j ≠ q → x j = y j
    · have hne : x q ≠ y q := by
        intro hq; apply hxy; funext j
        by_cases hj : j = q
        · subst hj; exact hq
        · exact hall j hj
      simp [hne]
    · simp [hall]

private lemma controlled_mul {n : ℕ} (c t : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    controlled c t A * controlled c t B = controlled c t (A * B) := by
  by_cases hct : c = t
  · subst hct
    have h1 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, controlled c c M = 1 := fun M => by
      ext x y; simp [controlled, Matrix.one_apply]
    rw [h1 A, h1 B, h1 (A * B), mul_one]
  · ext x y
    simp only [Matrix.mul_apply]
    by_cases hx : x c = 0
    · rw [Finset.sum_eq_single x]
      · simp [controlled, hct, hx]
      · intro z _ hzx
        simp [controlled, hct, hx, Ne.symm hzx]
      · intro h; exact absurd (Finset.mem_univ x) h
    · have hentry := congrFun (congrFun (onQubit_mul t A B) x) y
      simp only [Matrix.mul_apply] at hentry
      have hsum :
          ∑ z : Bits n, controlled c t A x z * controlled c t B z y =
            ∑ z : Bits n, onQubit t A x z * onQubit t B z y := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hzc : z c = 0
        · have hnot : ¬ ∀ j, j ≠ t → x j = z j := fun h => hx ((h c hct).trans hzc)
          simp [controlled, onQubit, hct, hx, hzc, hnot]
        · simp [controlled, onQubit, hct, hx, hzc]
      rw [hsum, hentry]
      simp [controlled, onQubit, hct, hx]

private lemma controlled_one {n : ℕ} (c t : Fin n) : controlled c t 1 = (1 : Op n) := by
  ext x y
  simp only [controlled, Matrix.of_apply, Matrix.one_apply]
  by_cases hct : c = t
  · simp [hct]
  · simp only [hct, ite_false]
    by_cases hx : x c = 0
    · simp [hx]
    · simp only [hx, ite_false]
      have h1 := congrFun (congrFun (onQubit_one t) x) y
      simpa [onQubit, Matrix.one_apply] using h1

private def invGate {n : ℕ} : Gate n → Gate n
  | .S q => .Sdg q
  | .Sdg q => .S q
  | .T q => .Tdg q
  | .Tdg q => .T q
  | g => g

private lemma clifford_gate_inv_mul {n : ℕ} (g : Gate n) (hg : g.isT = false) :
    (invGate g).mat * g.mat = 1 := by
  cases g with
  | H q => simp [invGate, Gate.mat, onQubit_mul, matH_mul_self, onQubit_one]
  | S q => simp [invGate, Gate.mat, onQubit_mul, matSdg_mul_matS, onQubit_one]
  | Sdg q => simp [invGate, Gate.mat, onQubit_mul, matS_mul_matSdg, onQubit_one]
  | T q => simp [Gate.isT] at hg
  | Tdg q => simp [Gate.isT] at hg
  | X q => simp [invGate, Gate.mat, onQubit_mul, matX_mul_self, onQubit_one]
  | Z q => simp [invGate, Gate.mat, onQubit_mul, matZ_mul_self, onQubit_one]
  | CNOT c t => simp [invGate, Gate.mat, controlled_mul, matX_mul_self, controlled_one]
  | CZ c t => simp [invGate, Gate.mat, controlled_mul, matZ_mul_self, controlled_one]

private lemma foldl_mul_right {n : ℕ} (C : Circuit n) (M : Op n) :
    C.foldl (fun U g => g.mat * U) M = Circuit.mat C * M := by
  induction C generalizing M with
  | nil => simp [Circuit.mat]
  | cons g C ih =>
    simp only [Circuit.mat, List.foldl_cons, mul_one]
    rw [ih (g.mat * M), ih g.mat, Matrix.mul_assoc]

private lemma circuit_mat_append {n : ℕ} (C₁ C₂ : Circuit n) :
    Circuit.mat (C₁ ++ C₂) = Circuit.mat C₂ * Circuit.mat C₁ := by
  simp only [Circuit.mat, List.foldl_append]
  exact foldl_mul_right C₂ (Circuit.mat C₁)

private lemma circuit_mat_cons {n : ℕ} (g : Gate n) (C : Circuit n) :
    Circuit.mat (g :: C) = Circuit.mat C * g.mat := by
  simpa [Circuit.mat] using foldl_mul_right C g.mat

private lemma clifford_inv_mul {n : ℕ} (C : Circuit n) (hC : C.IsClifford) :
    Circuit.mat (C.reverse.map invGate) * Circuit.mat C = 1 := by
  induction C with
  | nil => simp [Circuit.mat]
  | cons g rest ih =>
    have hg : g.isT = false := hC g List.mem_cons_self
    have hrest : Circuit.IsClifford rest := fun a ha => hC a (List.mem_cons_of_mem _ ha)
    rw [List.reverse_cons, List.map_append, List.map_singleton,
      circuit_mat_append, circuit_mat_cons g rest]
    have hsingle : Circuit.mat [invGate g] = (invGate g).mat := by
      simp [Circuit.mat]
    rw [hsingle, Matrix.mul_assoc, ← Matrix.mul_assoc (Circuit.mat (rest.reverse.map invGate)),
      ih hrest, one_mul, clifford_gate_inv_mul g hg]

private lemma stabilizer_ne_zero {n : ℕ} {v : Amp n} (hv : IsStabilizerState v) : v ≠ 0 := by
  obtain ⟨C, hC, rfl⟩ := hv
  intro h0
  have hket : ket0 n = 0 := by
    calc ket0 n = (1 : Op n).mulVec (ket0 n) := (Matrix.one_mulVec _).symm
      _ = (Circuit.mat (C.reverse.map invGate) * Circuit.mat C).mulVec (ket0 n) := by
          rw [clifford_inv_mul C hC]
      _ = (Circuit.mat (C.reverse.map invGate)).mulVec (Circuit.out C) := by
          rw [← Matrix.mulVec_mulVec]; rfl
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have h1 : ket0 n 0 = 0 := congrFun hket 0
  simp [ket0] at h1

private def flipBit {n : ℕ} (q : Fin n) (x : Bits n) : Bits n :=
  Function.update x q (1 - x q)

private lemma onQubit_matX_apply {n : ℕ} (q : Fin n) (x y : Bits n) :
    onQubit q matX x y = if x = flipBit q y then 1 else 0 := by
  simp only [onQubit, Matrix.of_apply]
  by_cases hx : x = flipBit q y
  · subst hx
    have hall : ∀ j, j ≠ q → flipBit q y j = y j := fun j hj => by
      simp [flipBit, Function.update_of_ne hj]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
    simp only [ite_true, flipBit, Function.update_self]
    generalize y q = a
    fin_cases a <;> simp [matX]
  · simp only [hx, ite_false]
    split_ifs with hall
    · have hneq : x q ≠ 1 - y q := by
        intro heq
        apply hx
        funext j
        by_cases hj : j = q
        · subst hj; simpa [flipBit] using heq
        · simp [flipBit, Function.update_of_ne hj, hall j hj]
      generalize x q = a at hneq ⊢
      generalize y q = b at hneq ⊢
      fin_cases a <;> fin_cases b <;> simp_all [matX]
    · rfl

private lemma mulVec_X_ket {n : ℕ} (q : Fin n) (y : Bits n) :
    (Gate.X q).mat.mulVec (ket y) = ket (flipBit q y) := by
  funext z
  change ∑ w : Bits n, onQubit q matX z w * ket y w = ket (flipBit q y) z
  rw [Finset.sum_eq_single y]
  · rw [onQubit_matX_apply]
    simp [ket]
  · intro w _ hw
    simp [ket, hw]
  · intro h
    exact absurd (Finset.mem_univ y) h

private lemma ket_zero_eq_ket0 (n : ℕ) : ket (0 : Bits n) = ket0 n := rfl

private def xList {n : ℕ} (x : Bits n) : List (Fin n) → Circuit n
  | [] => []
  | q :: qs => if x q = 1 then Gate.X q :: xList x qs else xList x qs

private lemma xList_clifford {n : ℕ} (x : Bits n) (l : List (Fin n)) :
    (xList x l).IsClifford := by
  induction l with
  | nil => intro g hg; cases hg
  | cons q qs ih =>
    intro g hg
    unfold xList at hg
    split_ifs at hg
    · rcases List.mem_cons.mp hg with rfl | hmem
      · rfl
      · exact ih g hmem
    · exact ih g hg

private lemma foldl_mulVec_ket {n : ℕ} (x : Bits n) (l : List (Fin n)) (U : Op n) (y : Bits n)
    (hU : U.mulVec (ket0 n) = ket y) :
    (l.foldl (fun A q => if x q = 1 then (Gate.X q).mat * A else A) U).mulVec (ket0 n) =
      ket (l.foldl (fun w q => if x q = 1 then flipBit q w else w) y) := by
  induction l generalizing U y with
  | nil => exact hU
  | cons q qs ih =>
    simp only [List.foldl_cons]
    split_ifs with hq
    · apply ih
      rw [← Matrix.mulVec_mulVec, hU, mulVec_X_ket]
    · exact ih U y hU

private lemma foldl_xList_eq {n : ℕ} (x : Bits n) (l : List (Fin n)) (U : Op n) :
    (xList x l).foldl (fun A g => g.mat * A) U =
      l.foldl (fun A q => if x q = 1 then (Gate.X q).mat * A else A) U := by
  induction l generalizing U with
  | nil => rfl
  | cons q qs ih =>
    simp only [xList, List.foldl_cons]
    by_cases hq : x q = 1
    · simp only [hq, ite_true, List.foldl_cons]
      exact ih _
    · simp only [hq, ite_false]
      exact ih _

private lemma foldl_flip_apply {n : ℕ} (x : Bits n) (l : List (Fin n)) (hl : l.Nodup)
    (y : Bits n) (j : Fin n) :
    (l.foldl (fun w q => if x q = 1 then flipBit q w else w) y) j =
      if j ∈ l ∧ x j = 1 then 1 - y j else y j := by
  induction l generalizing y with
  | nil => simp
  | cons q qs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.foldl_cons]
    rw [ih hl.2]
    by_cases hjq : j = q
    · subst hjq
      have hnot : ¬ (j ∈ qs ∧ x j = 1) := fun h => hl.1 h.1
      simp only [hnot, ite_false]
      by_cases hxj : x j = 1
      · simp [hxj, flipBit]
      · simp [hxj]
    · have hmem : (j ∈ q :: qs ∧ x j = 1) ↔ (j ∈ qs ∧ x j = 1) := by
        simp [List.mem_cons, hjq]
      have hval : (if x q = 1 then flipBit q y else y) j = y j := by
        by_cases hxq : x q = 1
        · simp [hxq, flipBit, Function.update_of_ne hjq]
        · simp [hxq]
      simp only [hval, hmem]

private theorem ket_stab (n : ℕ) (x : Bits n) : IsStabilizerState (ket x) := by
  refine ⟨xList x (List.finRange n), xList_clifford x (List.finRange n), ?_⟩
  unfold Circuit.out Circuit.mat
  rw [foldl_xList_eq, foldl_mulVec_ket x (List.finRange n) 1 0 (by simp [ket_zero_eq_ket0])]
  congr 1
  funext j
  rw [foldl_flip_apply x (List.finRange n) (List.nodup_finRange n) 0 j]
  have hmem : j ∈ List.finRange n := List.mem_finRange j
  generalize hx : x j = a
  fin_cases a
  · simp [hmem]
  · simp [hmem]

private theorem stabRankLE_all {n : ℕ} (w : Amp n) : StabRankLE w (2 ^ n) := by
  have hcard : Fintype.card (Bits n) = 2 ^ n := by simp [Bits]
  let e : Fin (2 ^ n) ≃ Bits n := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun j => w (e j), fun j => ket (e j), fun j => ket_stab n (e j), ?_⟩
  funext y
  rw [Finset.sum_apply]
  change w y = ∑ j : Fin (2 ^ n), w (e j) * ket (e j) y
  rw [Equiv.sum_comp e (fun x : Bits n => w x * ket x y)]
  rw [Finset.sum_eq_single y]
  · simp [ket]
  · intro x _ hx
    simp [ket, Ne.symm hx]
  · intro h
    exact absurd (Finset.mem_univ y) h

private theorem rank_zero_iff (n : ℕ) (v : Amp n) : stabilizerRank v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    have hmem : StabRankLE v (stabilizerRank v) :=
      Nat.sInf_mem (s := {k | StabRankLE v k}) ⟨2 ^ n, stabRankLE_all v⟩
    rw [h0] at hmem
    obtain ⟨c, φ, _, hv⟩ := hmem
    rw [hv]
    simp
  · intro hv
    subst hv
    have h0 : StabRankLE (0 : Amp n) 0 :=
      ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
    exact Nat.le_zero.mp (Nat.sInf_le (s := {k | StabRankLE (0 : Amp n) k}) h0)

private theorem rank_stabilizer (n : ℕ) (v : Amp n) (hv : IsStabilizerState v) :
    stabilizerRank v = 1 := by
  have h1 : StabRankLE v 1 :=
    ⟨fun _ => 1, fun _ => v, fun _ => hv, by simp⟩
  have hle : stabilizerRank v ≤ 1 :=
    Nat.sInf_le (s := {k | StabRankLE v k}) h1
  have hne0 : stabilizerRank v ≠ 0 := by
    intro h0
    exact stabilizer_ne_zero hv ((rank_zero_iff n v).mp h0)
  omega

end PEqualBQP.Outside.L_sim_15

theorem PEqualBQP.Outside.L_sim_15 :
    (∀ (n : ℕ) (v : PEqualBQP.Amp n), PEqualBQP.stabilizerRank v = 0 ↔ v = 0) ∧
    (∀ (n : ℕ) (v : PEqualBQP.Amp n), PEqualBQP.IsStabilizerState v → PEqualBQP.stabilizerRank v = 1) :=
  ⟨PEqualBQP.Outside.L_sim_15.rank_zero_iff, PEqualBQP.Outside.L_sim_15.rank_stabilizer⟩
