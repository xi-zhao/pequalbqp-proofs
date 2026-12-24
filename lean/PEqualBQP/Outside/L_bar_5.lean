import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_bar_5
open PEqualBQP.UniformLanguages Turing

-- A finite transition table gives at most one output for any fixed input,
-- even if two purported clocks are different.
theorem final_of_le {α : Type} (f : α → Option α) (x a b : α) (m n : ℕ)
    (hm : (flip bind f)^[m] (some x) = some a) (halt : f a = none)
    (hn : (flip bind f)^[n] (some x) = some b) (hle : m ≤ n) : a = b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm, Function.iterate_add_apply, hm] at hn
  cases k with
  | zero => exact Option.some.inj hn
  | succ k =>
    rw [Function.iterate_succ_apply] at hn
    change (flip bind f)^[k] (f a) = some b at hn
    rw [halt] at hn
    have e : (flip bind f)^[k] none = none := Function.iterate_fixed (by rfl) k
    rw [e] at hn
    contradiction

theorem output_unique {s : ℕ} (M : Machine s) (x y z : Word) (m n : ℕ)
    (hy : OutputsWithin M x y m) (hz : OutputsWithin M x z n) : y = z := by
  obtain ⟨a, ⟨ha⟩, da, ra⟩ := hy
  obtain ⟨b, ⟨hb⟩, db, rb⟩ := hz
  have ab : a = b := by
    rcases le_total ha.steps hb.steps with h | h
    · exact final_of_le _ _ _ _ _ _ ha.evals_in_steps da hb.evals_in_steps h
    · exact (final_of_le _ _ _ _ _ _ hb.evals_in_steps db ha.evals_in_steps h).symm
  subst b
  have eq := ra.symm.trans rb
  apply List.ext_getElem?
  intro i
  have he := congrArg (fun w => ListBlank.nth w i) eq
  simp only [ListBlank.nth_mk, List.getI_eq_getElem?_getD, List.getElem?_map] at he
  change (y[i]?.map some).getD none = (z[i]?.map some).getD none at he
  cases hy : y[i]? <;> cases hz : z[i]? <;> simp [hy, hz] at he ⊢
  exact he

-- Move left/right and the three possible writes admit finite encodings.
def action : TM0.Stmt (Option Bool) → Bool ⊕ Option Bool
  | .move .left => .inl false
  | .move .right => .inl true
  | .write a => .inr a

theorem action_inj : Function.Injective action := by
  rintro ((_ | _) | a) ((_ | _) | b) eq <;> simp [action] at eq ⊢
  exact eq

local instance (s : ℕ) : Countable (Machine s) := by
  let : Countable (TM0.Stmt (Option Bool)) := action_inj.countable
  unfold Machine TM0.Machine
  infer_instance

abbrev Device := Σ s : ℕ, Machine s

def classicalLanguage (d : Device) : DecisionLanguage :=
  {x : Word | ∃ t, OutputsWithin d.2 x [true] t}

def quantumLanguage (d : Device) : DecisionLanguage :=
  {x : Word | ∃ F : ∀ n, Program QGate n,
    (∀ n, ∃ t, OutputsWithin d.2 (List.replicate n true) ((F n).code QGate.code) t) ∧
    (2 : ℝ)/3 ≤ acceptance F x}

theorem countable_P : P.Countable := by
  apply (Set.countable_range classicalLanguage).mono
  rintro L ⟨f, ⟨s,M,c,k,h⟩, e⟩
  refine ⟨⟨s,M⟩, Language.ext fun x => ?_⟩
  rw [e]
  change (∃ t, OutputsWithin M x [true] t) ↔ _
  constructor
  · rintro ⟨t, h'⟩
    have eq := output_unique M x [f x] [true] _ _ (h x) h'
    simpa using eq
  · intro he
    refine ⟨c * (x.length + 1) ^ k, ?_⟩
    rw [← he]
    exact h x

theorem countable_BQP : BQP.Countable := by
  apply (Set.countable_range quantumLanguage).mono
  rintro L ⟨F, ⟨s,M,c,k,h⟩, _, gap⟩
  refine ⟨⟨s,M⟩, Language.ext fun x => ?_⟩
  constructor
  · rintro ⟨G, g, yes⟩
    have eq : G = F := by
      funext n
      obtain ⟨t, gt⟩ := g n
      exact Description.code_injective n (output_unique M _ _ _ _ _ gt (h n))
    subst G
    by_contra hn
    have hno := (gap x).2 hn
    linarith
  · intro hx
    exact ⟨F, fun n => ⟨_, h n⟩, (gap x).1 hx⟩

def lengthLanguage (U : Set ℕ) : DecisionLanguage := {x : Word | x.length ∈ U}

theorem lengthLanguage_inj : Function.Injective lengthLanguage := by
  intro U V h
  ext n
  have he : List.replicate n true ∈ lengthLanguage U ↔ List.replicate n true ∈ lengthLanguage V :=
    by rw [h]
  change (List.replicate n true).length ∈ U ↔ (List.replicate n true).length ∈ V at he
  simpa using he

theorem diagonal : ∃ U : Set ℕ, lengthLanguage U ∉ P ∪ BQP := by
  obtain ⟨f,hf⟩ := Set.countable_iff_exists_injOn.mp (countable_P.union countable_BQP)
  by_contra! h
  exact Function.cantor_injective (f ∘ lengthLanguage)
    (fun U V e => lengthLanguage_inj (hf (h U) (h V) e))

end PEqualBQP.Outside.L_bar_5

open PEqualBQP.Outside.L_bar_5

theorem PEqualBQP.Outside.L_bar_5 :
    ∃ L : PEqualBQP.UniformLanguages.DecisionLanguage, L ∉ PEqualBQP.UniformLanguages.BQP := by
  obtain ⟨U, h⟩ := diagonal
  exact ⟨lengthLanguage U, fun hq => h (Or.inr hq)⟩
