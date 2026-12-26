-- Adapted from L_sep_12.lean in this repository (Apache-2.0).
-- OneMoreBench contributors. Modified for L-bar-24 to specialize the hybrid bound to two queries on 64 items.
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_bar_24

open PEqualBQP

private lemma sqrt2_sq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma inv_sqrt2_mul :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← sq, sqrt2_sq, one_div]

private lemma conj_omega_mul_omega : starRingEnd ℂ omega * omega = 1 := by
  have hs : starRingEnd ℂ omega = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    simp [omega, Complex.conj_ofReal, sub_eq_add_neg]
  rw [hs, omega, div_mul_div_comm, ← sq, sqrt2_sq]
  have hnum : (1 - Complex.I) * (1 + Complex.I) = 2 := by
    ring_nf
    rw [Complex.I_sq]
    norm_num
  rw [hnum]
  norm_num

private lemma matH_unitary : Matrix.conjTranspose matH * matH = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matH, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.conj_ofReal]
  · rw [inv_sqrt2_mul]; norm_num
  · ring
  · ring
  · have hneg : -1 / (Real.sqrt 2 : ℂ) * (-1 / (Real.sqrt 2 : ℂ)) =
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by ring
    rw [hneg, inv_sqrt2_mul]; norm_num

private lemma matS_unitary : Matrix.conjTranspose matS * matS = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matS, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma matSdg_unitary : Matrix.conjTranspose matSdg * matSdg = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matSdg, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma matT_unitary : Matrix.conjTranspose matT * matT = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matT, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      conj_omega_mul_omega]

private lemma matTdg_unitary : Matrix.conjTranspose matTdg * matTdg = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matTdg, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  rw [mul_comm, conj_omega_mul_omega]

private lemma matX_unitary : Matrix.conjTranspose matX * matX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma matZ_unitary : Matrix.conjTranspose matZ * matZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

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

private lemma onQubit_unitary {n : ℕ} (q : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (hg : Matrix.conjTranspose g * g = 1) :
    Matrix.conjTranspose (onQubit q g) * onQubit q g = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  by_cases hxy : ∀ j, j ≠ q → x j = y j
  · rw [sum_bits_eq_update q x]
    · have hx0 : ∀ j, j ≠ q → Function.update x q 0 j = x j := fun j hj => by simp [hj]
      have hx1 : ∀ j, j ≠ q → Function.update x q 1 j = x j := fun j hj => by simp [hj]
      have hy0 : ∀ j, j ≠ q → Function.update x q 0 j = y j := fun j hj => by simp [hj, hxy j hj]
      have hy1 : ∀ j, j ≠ q → Function.update x q 1 j = y j := fun j hj => by simp [hj, hxy j hj]
      simp only [onQubit, Matrix.of_apply, Function.update_self]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx0), ite_eq_left_of_eq_true _ _ (eq_true hy0),
          ite_eq_left_of_eq_true _ _ (eq_true hx1), ite_eq_left_of_eq_true _ _ (eq_true hy1)]
      have hentry := congrFun (congrFun hg (x q)) (y q)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply] at hentry
      rw [hentry]
      have hiff : x q = y q ↔ x = y := by
        constructor
        · intro hq
          funext j
          by_cases hj : j = q
          · subst hj; exact hq
          · exact hxy j hj
        · intro h; rw [h]
      simp [hiff]
    · intro z hz
      simp [onQubit, hz]
  · have hne : x ≠ y := fun h => hxy (fun j _ => by rw [h])
    simp only [hne, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hzx : ∀ j, j ≠ q → z j = x j
    · have hzy : ¬ ∀ j, j ≠ q → z j = y j := fun h =>
        hxy (fun j hj => (hzx j hj).symm.trans (h j hj))
      simp [onQubit, hzy]
    · simp [onQubit, hzx]

private lemma controlled_eq_one_self {n : ℕ} (c : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    controlled c c g = 1 := by
  ext x y
  simp [controlled, Matrix.one_apply]

private lemma controlled_unitary {n : ℕ} (c t : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (hg : Matrix.conjTranspose g * g = 1) :
    Matrix.conjTranspose (controlled c t g) * controlled c t g = 1 := by
  by_cases hct : c = t
  · subst hct
    rw [controlled_eq_one_self]
    simp
  · ext x y
    by_cases hx : x c = 0
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      have hcol : ∀ z : Bits n, controlled c t g z x = if z = x then 1 else 0 := by
        intro z
        by_cases hzc : z c = 0
        · simp [controlled, hct, hzc]
        · have hne : z ≠ x := fun h => hzc (by rw [h, hx])
          have hnot : ¬ ∀ j, j ≠ t → z j = x j := fun h => hzc ((h c hct).trans hx)
          simp [controlled, hct, hzc, hnot, hne]
      have hsum : ∑ z : Bits n, star (controlled c t g z x) * controlled c t g z y =
          controlled c t g x y := by
        rw [Finset.sum_eq_single x]
        · simp [hcol x]
        · intro z _ hzx
          simp [hcol z, hzx]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [hsum]
      simp [controlled, hct, hx]
    · have hentry := congrFun (congrFun (onQubit_unitary t g hg) x) y
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using
        (by
          calc ∑ z : Bits n, star (controlled c t g z x) * controlled c t g z y
              = ∑ z : Bits n, star (onQubit t g z x) * onQubit t g z y := by
                  apply Finset.sum_congr rfl
                  intro z _
                  by_cases hzc : z c = 0
                  · have hne : z ≠ x := fun h => hx (by rw [← h, hzc])
                    have hnot : ¬ ∀ j, j ≠ t → z j = x j := fun h => hx ((h c hct).symm.trans hzc)
                    simp [controlled, onQubit, hct, hzc, hne, hnot]
                  · simp [controlled, onQubit, hct, hzc]
            _ = (1 : Op n) x y := by
                  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using hentry)

private lemma gate_conjTranspose_mul {n : ℕ} (g : Gate n) :
    Matrix.conjTranspose g.mat * g.mat = 1 := by
  cases g with
  | H q => exact onQubit_unitary q _ matH_unitary
  | S q => exact onQubit_unitary q _ matS_unitary
  | Sdg q => exact onQubit_unitary q _ matSdg_unitary
  | T q => exact onQubit_unitary q _ matT_unitary
  | Tdg q => exact onQubit_unitary q _ matTdg_unitary
  | X q => exact onQubit_unitary q _ matX_unitary
  | Z q => exact onQubit_unitary q _ matZ_unitary
  | CNOT c t => exact controlled_unitary c t _ matX_unitary
  | CZ c t => exact controlled_unitary c t _ matZ_unitary

private lemma phaseOracle_conjTranspose_mul {n : ℕ} (f : Bits n → Bool) :
    Matrix.conjTranspose (phaseOracle f) * phaseOracle f = 1 := by
  have hconj : Matrix.conjTranspose (phaseOracle f) = phaseOracle f := by
    ext x y
    simp only [Matrix.conjTranspose_apply, phaseOracle, Matrix.diagonal]
    by_cases hxy : x = y
    · subst hxy
      cases hfx : f x <;> simp [hfx]
    · have hyx : y ≠ x := Ne.symm hxy
      simp [hxy, hyx]
  rw [hconj, phaseOracle, Matrix.diagonal_mul_diagonal]
  ext x y
  simp only [Matrix.diagonal, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    cases hfx : f x <;> simp [hfx]
  · simp [hxy]

private noncomputable def step {n : ℕ} (f : Bits n → Bool) (o : Option (Gate n)) : Op n :=
  match o with
  | some g => g.mat
  | none => phaseOracle f

private lemma step_conjTranspose_mul {n : ℕ} (f : Bits n → Bool) (o : Option (Gate n)) :
    Matrix.conjTranspose (step f o) * step f o = 1 := by
  cases o with
  | some g => exact gate_conjTranspose_mul g
  | none => exact phaseOracle_conjTranspose_mul f

private lemma foldl_conjTranspose_mul {n : ℕ} (f : Bits n → Bool) (C : OCircuit n) :
    ∀ U : Op n, Matrix.conjTranspose U * U = 1 →
      Matrix.conjTranspose (C.foldl (fun V o => step f o * V) U) *
        (C.foldl (fun V o => step f o * V) U) = 1 := by
  induction C with
  | nil =>
      intro U hU
      exact hU
  | cons o rest ih =>
      intro U hU
      apply ih
      have hM : Matrix.conjTranspose (step f o) * step f o = 1 := step_conjTranspose_mul f o
      calc
        Matrix.conjTranspose (step f o * U) * (step f o * U)
            = (Matrix.conjTranspose U * Matrix.conjTranspose (step f o)) * (step f o * U) := by
                rw [Matrix.conjTranspose_mul]
        _ = Matrix.conjTranspose U * ((Matrix.conjTranspose (step f o) * step f o) * U) := by
                simp only [Matrix.mul_assoc]
        _ = Matrix.conjTranspose U * U := by
                rw [hM, Matrix.one_mul]
        _ = 1 := hU

private lemma ocircuit_conjTranspose_mul {n : ℕ} (f : Bits n → Bool) (C : OCircuit n) :
    Matrix.conjTranspose (OCircuit.mat f C) * OCircuit.mat f C = 1 :=
  foldl_conjTranspose_mul f C 1 (by simp)

private lemma ofReal_normSq (z : ℂ) : (Complex.normSq z : ℂ) = star z * z := by
  apply Complex.ext <;> simp [Complex.normSq_apply]
  ring

private lemma sum_star_mul_mulVec {n : ℕ} (U : Op n) (hU : Matrix.conjTranspose U * U = 1)
    (v : Amp n) :
    ∑ x : Bits n, star (U.mulVec v x) * U.mulVec v x = ∑ y : Bits n, star (v y) * v y := by
  calc ∑ x : Bits n, star (U.mulVec v x) * U.mulVec v x
      = ∑ x : Bits n,
          (∑ y : Bits n, star (U x y) * star (v y)) * (∑ z : Bits n, U x z * v z) := by
          apply Finset.sum_congr rfl
          intro x _
          congr 1
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul]
          apply Finset.sum_congr rfl
          intro y _
          ring
    _ = ∑ x : Bits n, ∑ y : Bits n, ∑ z : Bits n,
          (star (U x y) * U x z) * (star (v y) * v z) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          ring
    _ = ∑ y : Bits n, ∑ z : Bits n,
          (∑ x : Bits n, star (U x y) * U x z) * (star (v y) * v z) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro z _
          rw [← Finset.sum_mul]
    _ = ∑ y : Bits n, ∑ z : Bits n,
          (if y = z then (1 : ℂ) else 0) * (star (v y) * v z) := by
          apply Finset.sum_congr rfl
          intro y _
          apply Finset.sum_congr rfl
          intro z _
          have h := congrFun (congrFun hU y) z
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
          rw [h]
    _ = ∑ y : Bits n, star (v y) * v y := by
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.sum_eq_single y]
          · simp
          · intro z _ hzy
            have hyz : y ≠ z := fun h => hzy h.symm
            simp [hyz]
          · intro h; exact absurd (Finset.mem_univ y) h

private lemma normSq_sum_mulVec {n : ℕ} (U : Op n) (hU : Matrix.conjTranspose U * U = 1)
    (v : Amp n) :
    ∑ x : Bits n, Complex.normSq (U.mulVec v x) = ∑ x : Bits n, Complex.normSq (v x) := by
  apply Complex.ofReal_injective
  push_cast
  have h1 : ∑ x : Bits n, (Complex.normSq (U.mulVec v x) : ℂ) =
      ∑ x : Bits n, star (U.mulVec v x) * U.mulVec v x :=
    Finset.sum_congr rfl (fun x _ => ofReal_normSq _)
  have h2 : ∑ x : Bits n, (Complex.normSq (v x) : ℂ) =
      ∑ x : Bits n, star (v x) * v x :=
    Finset.sum_congr rfl (fun x _ => ofReal_normSq _)
  rw [h1, h2, sum_star_mul_mulVec U hU v]

private lemma normSq_sum_ket0 (n : ℕ) :
    ∑ x : Bits n, Complex.normSq (ket0 n x) = 1 := by
  rw [Finset.sum_eq_single (0 : Bits n)]
  · simp [ket0]
  · intro x _ hx
    simp [ket0, hx]
  · intro h; exact absurd (Finset.mem_univ (0 : Bits n)) h

private lemma normSq_sum_state {n : ℕ} (f : Bits n → Bool) (C : OCircuit n) :
    ∑ x : Bits n, Complex.normSq (Matrix.mulVec (OCircuit.mat f C) (ket0 n) x) = 1 := by
  rw [normSq_sum_mulVec _ (ocircuit_conjTranspose_mul f C), normSq_sum_ket0 n]

private lemma ocircuit_mat_snoc {n : ℕ} (f : Bits n → Bool) (C : OCircuit n) (o : Option (Gate n)) :
    OCircuit.mat f (C ++ [o]) = step f o * OCircuit.mat f C := by
  unfold OCircuit.mat
  rw [List.foldl_append]
  rfl

private lemma phaseOracle_false_mulVec {n : ℕ} (v : Amp n) :
    Matrix.mulVec (phaseOracle (fun _ => false)) v = v := by
  funext x
  simp [phaseOracle]

private lemma normSq_neg_two : Complex.normSq (-2 : ℂ) = 4 := by
  simp
  norm_num

private lemma normSq_sum_phaseOracle_delta_sub {n : ℕ} (m : Bits n) (v : Amp n) :
    ∑ x : Bits n,
      Complex.normSq (Matrix.mulVec (phaseOracle (fun y => decide (y = m))) v x - v x) =
    4 * Complex.normSq (v m) := by
  rw [Finset.sum_eq_single m]
  · have hm : Matrix.mulVec (phaseOracle (fun y => decide (y = m))) v m - v m =
        (-2 : ℂ) * v m := by
      simp [phaseOracle, Matrix.mulVec_diagonal]
      ring
    rw [hm, map_mul, normSq_neg_two]
  · intro x _ hxm
    have hx : Matrix.mulVec (phaseOracle (fun y => decide (y = m))) v x - v x = 0 := by
      simp [phaseOracle, Matrix.mulVec_diagonal, hxm]
    rw [hx, map_zero]
  · intro h
    exact absurd (Finset.mem_univ m) h

private lemma normSq_add_mul_le (q : ℝ) (z w : ℂ) :
    q * Complex.normSq (z + w) ≤
      (q + 1) * Complex.normSq z + q * (q + 1) * Complex.normSq w := by
  have hnonneg : 0 ≤ Complex.normSq (z - (q : ℂ) * w) := Complex.normSq_nonneg _
  have hid :
      (q + 1) * Complex.normSq z + q * (q + 1) * Complex.normSq w - q * Complex.normSq (z + w) =
      Complex.normSq (z - (q : ℂ) * w) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  linarith

private noncomputable def bbbvDist {n : ℕ} (C : OCircuit n) : ℝ :=
  ∑ m : Bits n, ∑ x : Bits n,
    Complex.normSq
      (Matrix.mulVec (OCircuit.mat (fun y => decide (y = m)) C) (ket0 n) x -
       Matrix.mulVec (OCircuit.mat (fun _ => false) C) (ket0 n) x)

private lemma bbbv_bound (n : ℕ) (C : OCircuit n) :
    bbbvDist C ≤ 4 * ((OCircuit.queries C : ℝ) ^ 2) := by
  refine List.reverseRecOn C ?_ ?_
  · simp [bbbvDist, OCircuit.mat, OCircuit.queries]
  · intro C o ih
    cases o with
    | some g =>
        have hq : OCircuit.queries (C ++ [some g]) = OCircuit.queries C := by
          simp [OCircuit.queries, List.count_append]
        have hdist : bbbvDist (C ++ [some g]) = bbbvDist C := by
          unfold bbbvDist
          apply Finset.sum_congr rfl
          intro m _
          have hstep :
              (fun x =>
                Matrix.mulVec (OCircuit.mat (fun y => decide (y = m)) (C ++ [some g])) (ket0 n) x -
                Matrix.mulVec (OCircuit.mat (fun _ => false) (C ++ [some g])) (ket0 n) x) =
              Matrix.mulVec g.mat
                (Matrix.mulVec (OCircuit.mat (fun y => decide (y = m)) C) (ket0 n) -
                 Matrix.mulVec (OCircuit.mat (fun _ => false) C) (ket0 n)) := by
            funext x
            rw [ocircuit_mat_snoc, ocircuit_mat_snoc]
            simp only [step, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
            rfl
          calc ∑ x : Bits n,
                Complex.normSq
                  (Matrix.mulVec (OCircuit.mat (fun y => decide (y = m)) (C ++ [some g])) (ket0 n) x -
                   Matrix.mulVec (OCircuit.mat (fun _ => false) (C ++ [some g])) (ket0 n) x)
              = ∑ x : Bits n,
                  Complex.normSq
                    (Matrix.mulVec g.mat
                      (Matrix.mulVec (OCircuit.mat (fun y => decide (y = m)) C) (ket0 n) -
                       Matrix.mulVec (OCircuit.mat (fun _ => false) C) (ket0 n)) x) := by
                  apply Finset.sum_congr rfl
                  intro x _
                  rw [congrFun hstep x]
            _ = ∑ x : Bits n,
                  Complex.normSq
                    ((Matrix.mulVec (OCircuit.mat (fun y => decide (y = m)) C) (ket0 n) -
                      Matrix.mulVec (OCircuit.mat (fun _ => false) C) (ket0 n)) x) :=
                  normSq_sum_mulVec g.mat (gate_conjTranspose_mul g) _
        rw [hdist, hq]
        exact ih
    | none =>
        have hq : OCircuit.queries (C ++ [none]) = OCircuit.queries C + 1 := by
          simp [OCircuit.queries, List.count_append]
        let u : Bits n → Amp n := fun m =>
          Matrix.mulVec (OCircuit.mat (fun y => decide (y = m)) C) (ket0 n)
        let v : Amp n := Matrix.mulVec (OCircuit.mat (fun _ => false) C) (ket0 n)
        let a : Bits n → Bits n → ℂ := fun m x =>
          Matrix.mulVec (phaseOracle (fun y => decide (y = m))) (u m - v) x
        let b : Bits n → Bits n → ℂ := fun m x =>
          Matrix.mulVec (phaseOracle (fun y => decide (y = m))) v x - v x
        have hsplit : ∀ m x,
            Matrix.mulVec (OCircuit.mat (fun y => decide (y = m)) (C ++ [none])) (ket0 n) x -
            Matrix.mulVec (OCircuit.mat (fun _ => false) (C ++ [none])) (ket0 n) x =
            a m x + b m x := by
          intro m x
          rw [ocircuit_mat_snoc, ocircuit_mat_snoc]
          simp only [step, ← Matrix.mulVec_mulVec, phaseOracle_false_mulVec]
          dsimp only [a, b, u, v]
          rw [Matrix.mulVec_sub]
          simp only [Pi.sub_apply]
          ring
        have hAsum : ∑ m : Bits n, ∑ x : Bits n, Complex.normSq (a m x) = bbbvDist C := by
          unfold bbbvDist
          apply Finset.sum_congr rfl
          intro m _
          exact normSq_sum_mulVec (phaseOracle (fun y => decide (y = m)))
            (phaseOracle_conjTranspose_mul _) (u m - v)
        have hBsum : ∑ m : Bits n, ∑ x : Bits n, Complex.normSq (b m x) = 4 := by
          calc ∑ m : Bits n, ∑ x : Bits n, Complex.normSq (b m x)
              = ∑ m : Bits n, 4 * Complex.normSq (v m) := by
                  apply Finset.sum_congr rfl
                  intro m _
                  exact normSq_sum_phaseOracle_delta_sub m v
            _ = 4 * ∑ m : Bits n, Complex.normSq (v m) := by
                  rw [← Finset.mul_sum]
            _ = 4 * 1 := by
                  rw [normSq_sum_state (fun _ => false) C]
            _ = 4 := by ring
        have hDstep :
            bbbvDist (C ++ [none]) = ∑ m : Bits n, ∑ x : Bits n, Complex.normSq (a m x + b m x) := by
          unfold bbbvDist
          apply Finset.sum_congr rfl
          intro m _
          apply Finset.sum_congr rfl
          intro x _
          rw [hsplit m x]
        rw [hq, hDstep]
        by_cases hQ0 : OCircuit.queries C = 0
        · have hA0 : ∑ m : Bits n, ∑ x : Bits n, Complex.normSq (a m x) = 0 := by
            apply le_antisymm
            · rw [hAsum]
              simpa [hQ0] using ih
            · exact Finset.sum_nonneg (fun m _ => Finset.sum_nonneg (fun x _ => Complex.normSq_nonneg _))
          have ha_zero : ∀ m x, a m x = 0 := by
            intro m x
            have hm0 : ∑ y : Bits n, Complex.normSq (a m y) = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
                Finset.sum_nonneg (fun y _ => Complex.normSq_nonneg _))).mp hA0 m (Finset.mem_univ m)
            have hx0 : Complex.normSq (a m x) = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg _)).mp hm0 x (Finset.mem_univ x)
            exact Complex.normSq_eq_zero.mp hx0
          have hsum_eq :
              ∑ m : Bits n, ∑ x : Bits n, Complex.normSq (a m x + b m x) =
              ∑ m : Bits n, ∑ x : Bits n, Complex.normSq (b m x) := by
            apply Finset.sum_congr rfl
            intro m _
            apply Finset.sum_congr rfl
            intro x _
            rw [ha_zero m x, zero_add]
          rw [hsum_eq, hBsum, hQ0]
          norm_num
        · have hQpos : (0 : ℝ) < (OCircuit.queries C : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ0)
          set Q : ℝ := (OCircuit.queries C : ℝ)
          have hQ1 : 0 ≤ Q + 1 := by linarith
          apply le_of_mul_le_mul_left _ hQpos
          calc Q * ∑ m : Bits n, ∑ x : Bits n, Complex.normSq (a m x + b m x)
              = ∑ m : Bits n, ∑ x : Bits n, Q * Complex.normSq (a m x + b m x) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro m _
                  rw [Finset.mul_sum]
            _ ≤ ∑ m : Bits n, ∑ x : Bits n,
                  ((Q + 1) * Complex.normSq (a m x) + Q * (Q + 1) * Complex.normSq (b m x)) := by
                  apply Finset.sum_le_sum
                  intro m _
                  apply Finset.sum_le_sum
                  intro x _
                  exact normSq_add_mul_le Q (a m x) (b m x)
            _ = (Q + 1) * (∑ m : Bits n, ∑ x : Bits n, Complex.normSq (a m x)) +
                Q * (Q + 1) * (∑ m : Bits n, ∑ x : Bits n, Complex.normSq (b m x)) := by
                  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = (Q + 1) * bbbvDist C + Q * (Q + 1) * 4 := by
                  rw [hAsum, hBsum]
            _ ≤ (Q + 1) * (4 * Q ^ 2) + Q * (Q + 1) * 4 := by
                  have hmul := mul_le_mul_of_nonneg_left ih hQ1
                  linarith
            _ = Q * (4 * (((OCircuit.queries C + 1 : ℕ) : ℝ) ^ 2)) := by
                  push_cast
                  ring

private lemma normSq_le_two_sub_add_two (a b : ℂ) :
    Complex.normSq a ≤ 2 * Complex.normSq (a - b) + 2 * Complex.normSq b := by
  have h := normSq_add_mul_le 1 (a - b) b
  have hab : (a - b) + b = a := by ring
  rw [hab] at h
  linarith

private lemma grover_lb (n : ℕ) (C : OCircuit n)
    (hm : ∀ m : Bits n,
      (2 : ℝ) / 3 ≤
        Complex.normSq (Matrix.mulVec (OCircuit.mat (fun y => decide (y = m)) C) (ket0 n) m)) :
    2 ^ n ≤ 12 * OCircuit.queries C ^ 2 + 3 := by
  have hpoint : ∀ m : Bits n,
      (2 : ℝ) / 3 ≤
        2 * (∑ x : Bits n,
          Complex.normSq
            (Matrix.mulVec (OCircuit.mat (fun y => decide (y = m)) C) (ket0 n) x -
             Matrix.mulVec (OCircuit.mat (fun _ => false) C) (ket0 n) x)) +
        2 * Complex.normSq (Matrix.mulVec (OCircuit.mat (fun _ => false) C) (ket0 n) m) := by
    intro m
    have h1 := hm m
    have h2 := normSq_le_two_sub_add_two
      (Matrix.mulVec (OCircuit.mat (fun y => decide (y = m)) C) (ket0 n) m)
      (Matrix.mulVec (OCircuit.mat (fun _ => false) C) (ket0 n) m)
    have h3 :
        Complex.normSq
          (Matrix.mulVec (OCircuit.mat (fun y => decide (y = m)) C) (ket0 n) m -
           Matrix.mulVec (OCircuit.mat (fun _ => false) C) (ket0 n) m) ≤
        ∑ x : Bits n,
          Complex.normSq
            (Matrix.mulVec (OCircuit.mat (fun y => decide (y = m)) C) (ket0 n) x -
             Matrix.mulVec (OCircuit.mat (fun _ => false) C) (ket0 n) x) :=
      Finset.single_le_sum (fun x _ => Complex.normSq_nonneg _) (Finset.mem_univ m)
    linarith
  have hsum :
      ∑ _m : Bits n, ((2 : ℝ) / 3) ≤
      2 * bbbvDist C +
      2 * ∑ m : Bits n,
        Complex.normSq (Matrix.mulVec (OCircuit.mat (fun _ => false) C) (ket0 n) m) := by
    calc ∑ _m : Bits n, ((2 : ℝ) / 3)
        ≤ ∑ m : Bits n,
            (2 * (∑ x : Bits n,
              Complex.normSq
                (Matrix.mulVec (OCircuit.mat (fun y => decide (y = m)) C) (ket0 n) x -
                 Matrix.mulVec (OCircuit.mat (fun _ => false) C) (ket0 n) x)) +
             2 * Complex.normSq (Matrix.mulVec (OCircuit.mat (fun _ => false) C) (ket0 n) m)) :=
          Finset.sum_le_sum (fun m _ => hpoint m)
      _ = 2 * bbbvDist C +
          2 * ∑ m : Bits n,
            Complex.normSq (Matrix.mulVec (OCircuit.mat (fun _ => false) C) (ket0 n) m) := by
          unfold bbbvDist
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcard : (Finset.univ : Finset (Bits n)).card = 2 ^ n := by
    simp [Bits]
  have hlhs : ∑ _m : Bits n, ((2 : ℝ) / 3) = ((2 ^ n : ℕ) : ℝ) * ((2 : ℝ) / 3) := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hbbbv := bbbv_bound n C
  have hnorm := normSq_sum_state (fun _ => false) C
  rw [hlhs, hnorm] at hsum
  have hreal : ((2 ^ n : ℕ) : ℝ) ≤ ((12 * OCircuit.queries C ^ 2 + 3 : ℕ) : ℝ) := by
    push_cast at hsum ⊢
    linarith
  exact_mod_cast hreal

end PEqualBQP.Outside.L_bar_24

open PEqualBQP PEqualBQP.Outside.L_bar_24

theorem PEqualBQP.Outside.L_bar_24 :
    ¬ (∃ C : OCircuit 6, OCircuit.queries C ≤ 2 ∧ ∀ m : Bits 6, (2 : ℝ) / 3 ≤
      Complex.normSq ((OCircuit.mat (fun y => decide (y = m)) C).mulVec (ket0 6) m)) := by
  rintro ⟨C, hq, hm⟩
  have lower := grover_lb 6 C hm
  have upper : OCircuit.queries C ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left hq 2
  omega
