import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_sim_7
variable {n : ℕ}

theorem append_mat (D C : Circuit n) : Circuit.mat (D ++ C) = C.mat * D.mat := by
  let step := fun (U : Op n) (g : Gate n) => g.mat * U
  have fold (A : Op n) : C.foldl step (A * D.mat) = C.foldl step A * D.mat := by
    induction C generalizing A with
    | nil => rfl
    | cons g C ih =>
      simp only [List.foldl_cons,step,← Matrix.mul_assoc]
      exact ih (g.mat * A)
  rw [Circuit.mat,List.foldl_append]
  simpa only [one_mul,step,Circuit.mat] using fold 1

theorem preserve (C : Circuit n) (hC : C.IsClifford) (v : Amp n)
    (hv : IsStabilizerState v) : IsStabilizerState (C.mat.mulVec v) := by
  obtain ⟨D,hD,rfl⟩ := hv
  refine ⟨D ++ C,?_,?_⟩
  · intro g hg
    exact (List.mem_append.mp hg).elim (hD g) (hC g)
  · rw [Circuit.out,Circuit.out,append_mat,Matrix.mulVec_mulVec]

end PEqualBQP.Outside.L_sim_7

theorem PEqualBQP.Outside.L_sim_7 : ∀ (n k : ℕ) (v : PEqualBQP.Amp n) (C : PEqualBQP.Circuit n), PEqualBQP.Circuit.IsClifford C → PEqualBQP.StabRankLE v k → PEqualBQP.StabRankLE (Matrix.mulVec (PEqualBQP.Circuit.mat C) v) k := by
  intro n k v C hC hv
  obtain ⟨c,φ,hφ,rfl⟩ := hv
  refine ⟨c,fun j => C.mat.mulVec (φ j),fun j => PEqualBQP.Outside.L_sim_7.preserve C hC _ (hφ j),?_⟩
  simp only [Matrix.mulVec_sum,Matrix.mulVec_smul]
