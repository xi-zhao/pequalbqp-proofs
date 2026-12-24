import PEqualBQP.Defs

open PEqualBQP

theorem PEqualBQP.Outside.L_child_0c08f1f35fd3ef6932fb739172f92a12f3becd17ca1303046a2dd19044c776dc :
    ∀ (x1 : PEqualBQP.Circuit (1 : ℕ)) (x2 : PEqualBQP.Amp (1 : ℕ)),
      Matrix.mulVec x1.mat x2 =
        List.foldl (fun (x3 : PEqualBQP.Amp (1 : ℕ)) (x4 : PEqualBQP.Gate (1 : ℕ)) =>
          Matrix.mulVec x4.mat x3) x2 x1 := by
  intro C v
  -- The matrix accumulator encodes the gates already applied to v.
  have aux (gs : List (Gate 1)) (U : Op 1) :
      Matrix.mulVec (gs.foldl (fun M g => g.mat * M) U) v =
        gs.foldl (fun w g => Matrix.mulVec g.mat w) (Matrix.mulVec U v) := by
    induction gs generalizing U with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons, List.foldl_cons, ih, Matrix.mulVec_mulVec]
  simpa only [Circuit.mat, Matrix.one_mulVec] using aux C 1
