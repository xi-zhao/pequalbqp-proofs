import PEqualBQP.Defs

open Turing StateTransition PEqualBQP.UniformLanguages

namespace PEqualBQP.Outside.L_child_64c63418f245f28bcba7de5434bc4912de3f55d4488908aac7d25d57a9e8910a

-- State 0 records true, state 1 records false, and state 2 halts.
private def label (a : Bool) : Fin 3 := if a then 0 else 1

private def machine : Machine 2 := fun q c =>
  if q = 2 then none
  else
    match c with
    | some b => some (label (decide (q = 0) && b), .move .right)
    | none => some (2, .write (some (decide (q = 0))))

private def scan (a : Bool) (L : ListBlank (Option Bool)) (xs : Word) :
    TM0.Cfg (Option Bool) (Fin 3) :=
  ⟨label a, Tape.mk' L (ListBlank.mk (xs.map some))⟩

-- With any left half-tape, one move per remaining bit and one write suffice.
private theorem run (xs : Word) (a : Bool) (L : ListBlank (Option Bool)) :
    ∃ z, Nonempty (EvalsToInTime (TM0.step machine) (scan a L xs) (some z) (xs.length + 1)) ∧
      TM0.step machine z = none ∧
      z.Tape.right₀ = ListBlank.mk [some (xs.foldl Bool.and a)] := by
  induction xs generalizing a L with
  | nil =>
    let z : TM0.Cfg (Option Bool) (Fin 3) := ⟨2, ⟨some a, L, ListBlank.mk []⟩⟩
    have h : TM0.step machine (scan a L []) = some z := by cases a <;> rfl
    exact ⟨z, ⟨⟨⟨1, h⟩, le_rfl⟩⟩, rfl, rfl⟩
  | cons b xs ih =>
    have h : TM0.step machine (scan a L (b :: xs)) =
        some (scan (a && b) (L.cons (some b)) xs) := by cases a <;> rfl
    obtain ⟨z, ⟨rest⟩, stop, out⟩ := ih (a && b) (L.cons (some b))
    exact ⟨z, ⟨EvalsToInTime.trans _ 1 _ _ _ _ ⟨⟨1, h⟩, le_rfl⟩ rest⟩, stop, out⟩

end PEqualBQP.Outside.L_child_64c63418f245f28bcba7de5434bc4912de3f55d4488908aac7d25d57a9e8910a

open PEqualBQP.Outside.L_child_64c63418f245f28bcba7de5434bc4912de3f55d4488908aac7d25d57a9e8910a

theorem PEqualBQP.Outside.L_child_64c63418f245f28bcba7de5434bc4912de3f55d4488908aac7d25d57a9e8910a :
    PEqualBQP.UniformLanguages.PolyTransduces id fun (x1 : PEqualBQP.UniformLanguages.Word) =>
      [List.foldl Bool.and Bool.true x1] := by
  refine ⟨2, machine, 1, 1, ?_⟩
  intro xs
  rw [pow_one, one_mul]
  exact run xs true (ListBlank.mk [])
