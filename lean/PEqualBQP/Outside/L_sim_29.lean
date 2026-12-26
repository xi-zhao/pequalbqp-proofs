import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sim_29

variable {n : ℕ}

-- The first gate acts first, so it multiplies the remaining circuit on the right.
private lemma mat_cons (g : Gate n) (C : Circuit n) :
    Circuit.mat (g :: C) = C.mat * g.mat := by
  have fold (D : Circuit n) (A B : Op n) :
      D.foldl (fun U h => h.mat * U) (A * B) =
        D.foldl (fun U h => h.mat * U) A * B := by
    induction D generalizing A with
    | nil => rfl
    | cons h D ih =>
      simp only [List.foldl_cons, ← mul_assoc]
      exact ih (h.mat * A)
  simp only [Circuit.mat, List.foldl_cons]
  simpa only [one_mul, mul_one] using fold C 1 g.mat

-- Fix the initial point and sum freely over the remaining path.
private lemma start {m : ℕ} (x : Bits n) (f : (Fin (m+1) → Bits n) → ℂ) :
    (∑ p, if p 0 = x then f p else 0) =
      ∑ p : Fin m → Bits n, f (Fin.cons x p) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bits n)),
    Fintype.sum_prod_type, Finset.sum_comm]
  simp

private noncomputable def pathWeight (C : Circuit n) (p : Fin (C.length + 1) → Bits n) : ℂ :=
  ∏ i : Fin C.length, (C[i.val]'i.isLt).mat (p i.succ) (p i.castSucc)

private lemma weight_cons (g : Gate n) (C : Circuit n) (x : Bits n)
    (p : Fin (C.length + 1) → Bits n) :
    pathWeight (g :: C) (Fin.cons x p) = g.mat (p 0) x * pathWeight C p := by
  unfold pathWeight
  erw [Fin.prod_univ_succ (n := C.length)]
  simp [Fin.castSucc_succ]

private noncomputable def paths (C : Circuit n) (x y : Bits n) : ℂ :=
  ∑ p : Fin (C.length + 1) → Bits n,
    if p 0 = x then (if p (Fin.last C.length) = y then pathWeight C p else 0) else 0

private lemma nil_paths (x y : Bits n) : paths [] x y = (1 : Op n) y x := by
  unfold paths
  rw [start]
  simp [pathWeight, Matrix.one_apply, eq_comm]

-- The sum over the intermediate basis string collapses at the head of the tail path.
private lemma cons_paths (g : Gate n) (C : Circuit n) (x y : Bits n) :
    paths (g :: C) x y = ∑ z, paths C z y * g.mat z x := by
  unfold paths
  rw [start]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro p _
  simp only [List.length_cons, ← Fin.succ_last, Fin.cons_succ, weight_cons]
  simp [mul_comm]

end PEqualBQP.Outside.L_sim_29

open PEqualBQP PEqualBQP.Outside.L_sim_29

theorem PEqualBQP.Outside.L_sim_29 :
    ∀ (n : ℕ) (C : Circuit n) (x y : Bits n),
      C.mat y x = ∑ p : Fin (C.length + 1) → Bits n,
        if p 0 = x ∧ p (Fin.last C.length) = y then
          ∏ i : Fin C.length, (C[i.val]'i.isLt).mat (p i.succ) (p i.castSucc)
        else 0 := by
  intro n C x y
  simp only [ite_and]
  change C.mat y x = paths C x y
  induction C generalizing x with
  | nil => rw [nil_paths]; rfl
  | cons g C ih =>
    rw [mat_cons, Matrix.mul_apply, cons_paths]
    simp_rw [ih]
