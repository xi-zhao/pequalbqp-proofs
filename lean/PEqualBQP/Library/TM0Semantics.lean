import PEqualBQP.Defs.UniformLanguages

/-!
# Exact one-step semantics for the fixed TM0 machine model

These lemmas expose the finite transition-table cases without changing the machine,
configuration, tape, or output definitions used by P and BQP.
-/

namespace PEqualBQP.UniformLanguages

/-- A successful TM0 step is exactly one transition-table entry followed by its
specified tape action. This is the semantic interface needed by a circuit-level
configuration encoder. -/
theorem tm0_step_eq_some_iff {s : ℕ} (M : Machine s)
    (q q' : Fin (s + 1)) (T : Turing.Tape (Option Bool))
    (T' : Turing.Tape (Option Bool)) :
    Turing.TM0.step M ⟨q, T⟩ = some ⟨q', T'⟩ ↔
      (∃ d, M q T.1 = some (q', Turing.TM0.Stmt.move d) ∧ T' = T.move d) ∨
      (∃ a, M q T.1 = some (q', Turing.TM0.Stmt.write a) ∧ T' = T.write a) := by
  unfold Turing.TM0.step
  cases h : M q T.1 with
  | none => simp [h]
  | some entry =>
      rcases entry with ⟨next, action⟩
      cases action <;> simp [h]

/-- A TM0 configuration is terminal exactly when its transition-table lookup
at the current state and scanned symbol is none. -/
theorem tm0_step_eq_none_iff {s : ℕ} (M : Machine s)
    (q : Fin (s + 1)) (T : Turing.Tape (Option Bool)) :
    Turing.TM0.step M ⟨q, T⟩ = none ↔ M q T.1 = none := by
  simp [Turing.TM0.step]

end PEqualBQP.UniformLanguages
