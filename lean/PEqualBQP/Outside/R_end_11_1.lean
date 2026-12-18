import PEqualBQP.Defs

theorem PEqualBQP.Outside.R_end_11_1 :
    (PEqualBQP.UniformLanguages.PolyTransduces
      (id : PEqualBQP.UniformLanguages.Word → PEqualBQP.UniformLanguages.Word)
      (fun x => PEqualBQP.UniformLanguages.field x.length ++ x ++ x)) →
    (∀ (f : PEqualBQP.UniformLanguages.Word → Bool)
        (u v : PEqualBQP.UniformLanguages.Word → PEqualBQP.UniformLanguages.Word),
      PEqualBQP.UniformLanguages.PolyTransduces id (fun x => [f x]) →
      PEqualBQP.UniformLanguages.PolyTransduces id
        (fun x => PEqualBQP.UniformLanguages.field (u x).length ++ u x ++ v x) →
      PEqualBQP.UniformLanguages.PolyTransduces id (fun x => f (u x) :: v x)) →
    (∀ g : PEqualBQP.UniformLanguages.Word → Bool,
      PEqualBQP.UniformLanguages.PolyTransduces id (fun x => [g x]) →
      PEqualBQP.UniformLanguages.PolyTransduces
        (fun p : Bool × PEqualBQP.UniformLanguages.Word => p.1 :: p.2)
        (fun p : Bool × PEqualBQP.UniformLanguages.Word => [p.1 || g p.2])) →
    (∀ (f : PEqualBQP.UniformLanguages.Word → Bool)
        (out : Bool × PEqualBQP.UniformLanguages.Word → PEqualBQP.UniformLanguages.Word),
      PEqualBQP.UniformLanguages.PolyTransduces id (fun x => f x :: x) →
      PEqualBQP.UniformLanguages.PolyTransduces
        (fun p : Bool × PEqualBQP.UniformLanguages.Word => p.1 :: p.2) out →
      PEqualBQP.UniformLanguages.PolyTransduces id (fun x => out (f x, x))) →
    (∀ L₁ L₂ : PEqualBQP.UniformLanguages.DecisionLanguage,
      L₁ ∈ PEqualBQP.UniformLanguages.P →
      L₂ ∈ PEqualBQP.UniformLanguages.P →
      L₁ ⊔ L₂ ∈ PEqualBQP.UniformLanguages.P) := by
  intro hdup hframe hor hseq L₁ L₂ hL₁ hL₂
  rcases hL₁ with ⟨f₁, hf₁, hmem₁⟩
  rcases hL₂ with ⟨f₂, hf₂, hmem₂⟩
  have h1 := hframe f₁ id id hf₁ hdup
  have h2 := hor f₂ hf₂
  have hfin := hseq f₁ (fun p => [p.1 || f₂ p.2]) h1 h2
  refine ⟨fun x => f₁ x || f₂ x, hfin, ?_⟩
  intro x
  change (x ∈ L₁ ∨ x ∈ L₂) ↔ (f₁ x || f₂ x) = true
  rw [hmem₁ x, hmem₂ x, Bool.or_eq_true]
