import PEqualBQP.Defs

theorem PEqualBQP.Outside.R_end_10_1 :
    (∀ f : PEqualBQP.UniformLanguages.Word → Bool,
      PEqualBQP.UniformLanguages.PolyTransduces id (fun x => [f x]) →
      PEqualBQP.UniformLanguages.PolyTransduces id (fun x => f x :: x)) →
    (∀ g : PEqualBQP.UniformLanguages.Word → Bool,
      PEqualBQP.UniformLanguages.PolyTransduces id (fun x => [g x]) →
      PEqualBQP.UniformLanguages.PolyTransduces id
        (fun w : PEqualBQP.UniformLanguages.Word => [w.headD false, g w.tail])) →
    (PEqualBQP.UniformLanguages.PolyTransduces
      (id : PEqualBQP.UniformLanguages.Word → PEqualBQP.UniformLanguages.Word)
      (fun w => [w.foldl Bool.and true])) →
    (∀ b c : PEqualBQP.UniformLanguages.Word → PEqualBQP.UniformLanguages.Word,
      PEqualBQP.UniformLanguages.PolyTransduces id b →
      PEqualBQP.UniformLanguages.PolyTransduces id c →
      PEqualBQP.UniformLanguages.PolyTransduces id (fun x => c (b x))) →
    (∀ L₁ L₂ : PEqualBQP.UniformLanguages.DecisionLanguage,
      L₁ ∈ PEqualBQP.UniformLanguages.P →
      L₂ ∈ PEqualBQP.UniformLanguages.P →
      L₁ ⊓ L₂ ∈ PEqualBQP.UniformLanguages.P) := by
  intro hpre hpair hand hcomp L₁ L₂ hL₁ hL₂
  rcases hL₁ with ⟨f₁, hf₁, hmem₁⟩
  rcases hL₂ with ⟨f₂, hf₂, hmem₂⟩
  have h1 := hpre f₁ hf₁
  have h2 := hpair f₂ hf₂
  have h12 := hcomp (fun x => f₁ x :: x) (fun w => [w.headD false, f₂ w.tail]) h1 h2
  have hfin := hcomp (fun x => [f₁ x, f₂ x]) (fun w => [w.foldl Bool.and true]) h12 hand
  refine ⟨fun x => f₁ x && f₂ x, ?_, ?_⟩
  · simpa [List.foldl] using hfin
  · intro x
    change (x ∈ L₁ ∧ x ∈ L₂) ↔ (f₁ x && f₂ x) = true
    rw [hmem₁ x, hmem₂ x, Bool.and_eq_true]
