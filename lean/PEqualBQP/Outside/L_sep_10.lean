import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sep_10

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

private lemma foldl_mul_right {n : ℕ} (f : Bits n → Bool) (C : OCircuit n) :
    ∀ U V : Op n,
      C.foldl (fun W o => step f o * W) (U * V) =
        C.foldl (fun W o => step f o * W) U * V := by
  induction C with
  | nil => intro U V; rfl
  | cons o rest ih =>
      intro U V
      simp only [List.foldl_cons]
      rw [← Matrix.mul_assoc]
      exact ih (step f o * U) V

private lemma ocircuit_mat_append {n : ℕ} (f : Bits n → Bool) (A B : OCircuit n) :
    OCircuit.mat f (A ++ B) = OCircuit.mat f B * OCircuit.mat f A := by
  change (A ++ B).foldl (fun W o => step f o * W) 1 = _
  rw [List.foldl_append]
  have h := foldl_mul_right f B 1 (OCircuit.mat f A)
  rw [Matrix.one_mul] at h
  exact h

private lemma ocircuit_mat_split_none {n : ℕ} (f : Bits n → Bool) (A B : OCircuit n) :
    OCircuit.mat f (A ++ none :: B) =
      OCircuit.mat f B * (phaseOracle f * OCircuit.mat f A) := by
  have heq : A ++ none :: B = A ++ ([none] ++ B) := rfl
  rw [heq, ocircuit_mat_append, ocircuit_mat_append]
  have hnone : OCircuit.mat f [none] = phaseOracle f := by
    simp [OCircuit.mat]
  rw [hnone, Matrix.mul_assoc]

private lemma foldl_eq_of_not_mem_none {n : ℕ} (f g : Bits n → Bool) (D : OCircuit n) :
    none ∉ D → ∀ U : Op n,
      D.foldl (fun V o => step f o * V) U = D.foldl (fun V o => step g o * V) U := by
  induction D with
  | nil => intro _ U; rfl
  | cons o rest ih =>
      intro hmem U
      simp only [List.mem_cons, not_or] at hmem
      rcases hmem with ⟨hne, hrest⟩
      cases o with
      | none => exact absurd rfl hne
      | some gate => exact ih hrest _

private lemma ocircuit_mat_eq_of_not_mem_none {n : ℕ} (f g : Bits n → Bool) (D : OCircuit n)
    (hD : none ∉ D) : OCircuit.mat f D = OCircuit.mat g D :=
  foldl_eq_of_not_mem_none f g D hD 1

private lemma split_count_one {n : ℕ} (a : Option (Gate n)) :
    ∀ (L : OCircuit n), L.count a = 1 →
      ∃ A B : OCircuit n, L = A ++ a :: B ∧ a ∉ A ∧ a ∉ B := by
  intro L
  induction L with
  | nil =>
      intro h
      simp at h
  | cons x rest ih =>
      intro h
      by_cases hx : x = a
      · subst hx
        rw [List.count_cons_self] at h
        have h0 : rest.count x = 0 := by omega
        have hnot : x ∉ rest := List.count_eq_zero.mp h0
        exact ⟨[], rest, rfl, by simp, hnot⟩
      · have hne : (x == a) = false := beq_false_of_ne hx
        simp [List.count_cons, hne] at h
        rcases ih h with ⟨A, B, hL, hA, hB⟩
        refine ⟨x :: A, B, ?_, ?_, hB⟩
        · rw [hL]; rfl
        · simp [Ne.symm hx, hA]

private lemma phaseOracle_mulVec {n : ℕ} (f : Bits n → Bool) (v : Amp n) (x : Bits n) :
    Matrix.mulVec (phaseOracle f) v x = (if f x then (-1 : ℂ) else 1) * v x := by
  simp [phaseOracle, Matrix.mulVec_diagonal]

private lemma normSq_two : Complex.normSq (2 : ℂ) = 4 := by
  simp
  norm_num

private lemma normSq_neg_two : Complex.normSq (-2 : ℂ) = 4 := by
  simp
  norm_num

private lemma normSq_phaseOracle_diff {n : ℕ} (f g : Bits n → Bool) (v : Amp n) (x : Bits n) :
    Complex.normSq (Matrix.mulVec (phaseOracle f) v x - Matrix.mulVec (phaseOracle g) v x) =
      4 * (if f x ≠ g x then Complex.normSq (v x) else 0) := by
  rw [phaseOracle_mulVec, phaseOracle_mulVec]
  cases hfx : f x <;> cases hgx : g x
  · simp
  · have h : (if false = true then (-1 : ℂ) else 1) * v x -
        (if true = true then (-1 : ℂ) else 1) * v x = (2 : ℂ) * v x := by
      simp
      ring
    rw [h, map_mul, normSq_two, ite_eq_left (by decide)]
  · have h : (if true = true then (-1 : ℂ) else 1) * v x -
        (if false = true then (-1 : ℂ) else 1) * v x = (-2 : ℂ) * v x := by
      simp
      ring
    rw [h, map_mul, normSq_neg_two, ite_eq_left (by decide)]
  · simp

private lemma main_proof (n : ℕ) (C : OCircuit n) (hq : OCircuit.queries C = 1) :
    ∃ v : Amp n,
      (∑ x : Bits n, Complex.normSq (v x) = 1) ∧
      ∀ f g : Bits n → Bool,
        ∑ x : Bits n,
          Complex.normSq
            (Matrix.mulVec (OCircuit.mat f C) (ket0 n) x -
             Matrix.mulVec (OCircuit.mat g C) (ket0 n) x) =
        4 * ∑ x : Bits n, if f x ≠ g x then Complex.normSq (v x) else 0 := by
  rcases split_count_one (none : Option (Gate n)) C hq with ⟨A, B, hC, hA, hB⟩
  let v : Amp n := Matrix.mulVec (OCircuit.mat (fun _ => false) A) (ket0 n)
  refine ⟨v, ?_, ?_⟩
  · dsimp only [v]
    rw [normSq_sum_mulVec _ (ocircuit_conjTranspose_mul _ A), normSq_sum_ket0 n]
  · intro f g
    let UB : Op n := OCircuit.mat (fun _ => false) B
    have hBf : OCircuit.mat f B = UB := ocircuit_mat_eq_of_not_mem_none f _ B hB
    have hBg : OCircuit.mat g B = UB := ocircuit_mat_eq_of_not_mem_none g _ B hB
    have hAf : OCircuit.mat f A = OCircuit.mat (fun _ => false) A :=
      ocircuit_mat_eq_of_not_mem_none f _ A hA
    have hAg : OCircuit.mat g A = OCircuit.mat (fun _ => false) A :=
      ocircuit_mat_eq_of_not_mem_none g _ A hA
    have hstate_f :
        Matrix.mulVec (OCircuit.mat f C) (ket0 n) =
          Matrix.mulVec UB (Matrix.mulVec (phaseOracle f) v) := by
      rw [hC, ocircuit_mat_split_none, hBf, hAf]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hstate_g :
        Matrix.mulVec (OCircuit.mat g C) (ket0 n) =
          Matrix.mulVec UB (Matrix.mulVec (phaseOracle g) v) := by
      rw [hC, ocircuit_mat_split_none, hBg, hAg]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hstate_f, hstate_g]
    have hsub :
        (fun x => Matrix.mulVec UB (Matrix.mulVec (phaseOracle f) v) x -
                  Matrix.mulVec UB (Matrix.mulVec (phaseOracle g) v) x) =
        Matrix.mulVec UB (Matrix.mulVec (phaseOracle f) v - Matrix.mulVec (phaseOracle g) v) := by
      funext x
      rw [Matrix.mulVec_sub]
      rfl
    calc ∑ x : Bits n,
          Complex.normSq
            (Matrix.mulVec UB (Matrix.mulVec (phaseOracle f) v) x -
             Matrix.mulVec UB (Matrix.mulVec (phaseOracle g) v) x)
        = ∑ x : Bits n,
            Complex.normSq
              (Matrix.mulVec UB
                (Matrix.mulVec (phaseOracle f) v - Matrix.mulVec (phaseOracle g) v) x) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [congrFun hsub x]
      _ = ∑ x : Bits n,
            Complex.normSq
              ((Matrix.mulVec (phaseOracle f) v - Matrix.mulVec (phaseOracle g) v) x) :=
            normSq_sum_mulVec UB (ocircuit_conjTranspose_mul _ B) _
      _ = ∑ x : Bits n,
            4 * (if f x ≠ g x then Complex.normSq (v x) else 0) := by
            apply Finset.sum_congr rfl
            intro x _
            exact normSq_phaseOracle_diff f g v x
      _ = 4 * ∑ x : Bits n, if f x ≠ g x then Complex.normSq (v x) else 0 := by
            rw [← Finset.mul_sum]

end PEqualBQP.Outside.L_sep_10

theorem PEqualBQP.Outside.L_sep_10 :
    ∀ (n : ℕ) (C : PEqualBQP.OCircuit n),
      PEqualBQP.OCircuit.queries C = 1 →
      ∃ v : PEqualBQP.Amp n,
        (∑ x : PEqualBQP.Bits n, Complex.normSq (v x) = 1) ∧
        ∀ f g : PEqualBQP.Bits n → Bool,
          ∑ x : PEqualBQP.Bits n,
            Complex.normSq
              (Matrix.mulVec (PEqualBQP.OCircuit.mat f C) (PEqualBQP.ket0 n) x -
               Matrix.mulVec (PEqualBQP.OCircuit.mat g C) (PEqualBQP.ket0 n) x) =
          4 * ∑ x : PEqualBQP.Bits n,
            if f x ≠ g x then Complex.normSq (v x) else 0 :=
  PEqualBQP.Outside.L_sep_10.main_proof
