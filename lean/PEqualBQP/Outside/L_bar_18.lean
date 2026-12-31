import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_bar_18

variable {n : ℕ}

private abbrev Oracle (n : ℕ) := Bits n → Bool

private def hits (f : Oracle n) := Finset.univ.filter (fun x => f x = true)

private noncomputable def parity (f : Oracle n) : ℝ :=
  if (hits f).card % 2 = 0 then 1 else -1

private def toggle (z : Bits n) (f : Oracle n) : Oracle n :=
  Function.update f z (!(f z))

private lemma twice (z : Bits n) : Function.Involutive (toggle z) := by
  intro f
  simp [toggle]

private lemma odd_flip (z : Bits n) (f : Oracle n) : parity (toggle z f) = -parity f := by
  have step (g : Oracle n) (hg : g z = false) : parity (toggle z g) = -parity g := by
    have eq : hits (toggle z g) = insert z (hits g) := by
      ext x
      by_cases hx : x = z <;> simp [hits, toggle, hx, hg]
    have fresh : z ∉ hits g := by simp [hits, hg]
    rw [parity, parity, eq, Finset.card_insert_of_notMem fresh]
    split_ifs <;> first | omega | simp
  cases h : f z with
  | false => exact step f h
  | true =>
    have q := step (toggle z f) (by simp [toggle, h])
    rw [twice z f] at q
    simpa only [neg_neg] using (congrArg Neg.neg q).symm

-- Any function insensitive to one oracle bit has zero full-parity coefficient.
private lemma cancel (S : Finset (Bits n)) (g : Oracle n → ℂ)
    (small : S.card < 2 ^ n)
    (locality : ∀ f h : Oracle n, (∀ i ∈ S, f i = h i) → g f = g h) :
    ∑ f, (parity f : ℂ) * g f = 0 := by
  have missing : ∃ z, z ∉ S := by
    by_contra! h
    have e : S = Finset.univ := Finset.eq_univ_of_forall h
    simp [e, Bits] at small
  obtain ⟨z, hz⟩ := missing
  let e := (twice z).toPerm _
  have fix (f : Oracle n) : g (toggle z f) = g f := by
    apply locality
    intro i hi
    have ne : i ≠ z := fun eq => hz (eq ▸ hi)
    simp [toggle, ne]
  have h := Equiv.sum_comp e (fun f => (parity f : ℂ) * g f)
  change (∑ f, (parity (toggle z f) : ℂ) * g (toggle z f)) = _ at h
  simp only [odd_flip, fix, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib] at h
  exact neg_eq_self.mp h

private noncomputable def psi (C : OCircuit n) (f : Oracle n) : Amp n :=
  (OCircuit.mat f C).mulVec (ket0 n)

-- A query contributes at most two new coordinates to a density matrix
-- entry, one from each of the two amplitudes.
private lemma invisible (C : OCircuit n) (x y : Bits n) (S : Finset (Bits n))
    (g : Oracle n → ℂ) (bound : S.card + 2 * OCircuit.queries C < 2 ^ n)
    (locality : ∀ f h : Oracle n, (∀ i ∈ S, f i = h i) → g f = g h) :
    ∑ f, (parity f : ℂ) * g f * (star (psi C f x) * psi C f y) = 0 := by
  induction C using List.reverseRecOn generalizing x y S g with
  | nil =>
    simp_rw [mul_assoc]
    apply cancel S _ (by omega)
    intro f h e
    simp only [psi, OCircuit.mat, List.foldl_nil, locality f h e]
  | append_singleton C a ih =>
    cases a with
    | none =>
      let T := insert x (insert y S)
      let phase (f : Oracle n) (i : Bits n) : ℂ := if f i then -1 else 1
      have step (f : Oracle n) (i : Bits n) :
          psi (C ++ [none]) f i = phase f i * psi C f i := by
        have mat : OCircuit.mat f (C ++ [none]) = phaseOracle f * OCircuit.mat f C := by
          simp [OCircuit.mat, List.foldl_append]
        rw [psi, mat, ← Matrix.mulVec_mulVec, phaseOracle, Matrix.mulVec_diagonal]
        rfl
      have budget : T.card + 2 * OCircuit.queries C < 2 ^ n := by
        have a := Finset.card_insert_le x (insert y S)
        have b := Finset.card_insert_le y S
        have q : OCircuit.queries (C ++ [none]) = OCircuit.queries C + 1 := by simp [OCircuit.queries]
        rw [q] at bound
        unfold T
        omega
      let k (f : Oracle n) := g f * (star (phase f x) * phase f y)
      have loc (f h : Oracle n) (e : ∀ i ∈ T, f i = h i) : k f = k h := by
        have eq := locality f h (fun i hi => e i (by simp [T, hi]))
        simp only [k, phase, eq, e x (by simp [T]), e y (by simp [T])]
      refine Eq.trans ?_ (ih x y T k budget loc)
      apply Finset.sum_congr rfl
      intro f _
      rw [step, step, star_mul]
      unfold k
      ring
    | some a =>
      have q : OCircuit.queries (C ++ [some a]) = OCircuit.queries C := by simp [OCircuit.queries]
      rw [q] at bound
      have step (f : Oracle n) (i : Bits n) :
          psi (C ++ [some a]) f i = ∑ j, a.mat i j * psi C f j := by
        have mat : OCircuit.mat f (C ++ [some a]) = a.mat * OCircuit.mat f C := by
          simp [OCircuit.mat, List.foldl_append]
        rw [psi, mat, ← Matrix.mulVec_mulVec]
        rfl
      simp only [step, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      have z := ih j i S g bound locality
      rw [← mul_zero (star (a.mat x j) * a.mat y i), ← z, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      ring

private lemma zero_bias (C : OCircuit n) (S : Finset (Bits n))
    (h : 2 * C.queries < 2 ^ n) :
    (∑ f : Oracle n, parity f *
      ((∑ x ∈ S, Complex.normSq (psi C f x)) - (1 : ℝ) / 2)) = 0 := by
  have const : (∑ f : Oracle n, parity f * ((1 : ℝ) / 2)) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    simp only [Complex.ofReal_mul]
    exact cancel ∅ (fun _ => ((1 / 2 : ℝ) : ℂ)) (by simp) (by intros; rfl)
  simp only [mul_sub, Finset.sum_sub_distrib, const, sub_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  apply Complex.ofReal_injective
  have key := invisible C x x ∅ (fun _ => 1) (by simpa using h) (by intros; rfl)
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero,
    Complex.normSq_eq_conj_mul_self, starRingEnd_apply, mul_one] using key


private lemma const_filter :
    (Finset.univ.filter (fun f : Oracle 2 => ∀ x y : Bits 2, f x = f y)) =
      {(fun _ => false), (fun _ => true)} := by
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    cases hf : f 0 with
    | false => left; funext x; rw [h x 0, hf]
    | true => right; funext x; rw [h x 0, hf]
  · rintro (rfl | rfl) <;> intro x y <;> rfl

private lemma parity_false : parity (fun _ : Bits 2 => false) = 1 := by
  simp [parity, hits]

private lemma parity_true : parity (fun _ : Bits 2 => true) = 1 := by
  simp [parity, hits]

private theorem lb18_main :
    ¬ (∃ (C : OCircuit 2) (S : Finset (Bits 2)), OCircuit.queries C ≤ 1 ∧
      ∀ f : Bits 2 → Bool, (∑ x ∈ S, Complex.normSq (Matrix.mulVec (OCircuit.mat f C) (ket0 2) x)) =
        if (∀ x y : Bits 2, f x = f y) then 1 else 0) := by
  rintro ⟨C, S, hq, hP⟩
  have hb := zero_bias C S (by norm_num; omega)
  have const : (∑ f : Oracle 2, parity f * ((1 : ℝ) / 2)) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    simp only [Complex.ofReal_mul]
    exact cancel ∅ (fun _ => ((1 / 2 : ℝ) : ℂ)) (by simp) (by intros; rfl)
  have hP' : ∀ f : Oracle 2, (∑ x ∈ S, Complex.normSq (psi C f x)) =
      if (∀ x y : Bits 2, f x = f y) then 1 else 0 := hP
  simp only [mul_sub, Finset.sum_sub_distrib, const, sub_zero, hP'] at hb
  rw [Finset.sum_congr rfl (fun f _ => mul_ite _ (parity f) 1 0), Finset.sum_ite,
    const_filter] at hb
  simp only [mul_one, mul_zero, Finset.sum_const_zero, add_zero] at hb
  rw [Finset.sum_pair (by
    intro h; have := congrFun h 0; simp at this), parity_false, parity_true] at hb
  norm_num at hb

end PEqualBQP.Outside.L_bar_18

theorem PEqualBQP.Outside.L_bar_18 : ¬ (∃ (C : PEqualBQP.OCircuit 2) (S : Finset (PEqualBQP.Bits 2)), PEqualBQP.OCircuit.queries C ≤ 1 ∧ ∀ f : PEqualBQP.Bits 2 → Bool, (∑ x ∈ S, Complex.normSq (Matrix.mulVec (PEqualBQP.OCircuit.mat f C) (PEqualBQP.ket0 2) x)) = if (∀ x y : PEqualBQP.Bits 2, f x = f y) then 1 else 0) :=
  PEqualBQP.Outside.L_bar_18.lb18_main
