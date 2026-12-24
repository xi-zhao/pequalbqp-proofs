import PEqualBQP.Defs

open PEqualBQP.UniformLanguages Turing

-- Evaluate both uniform families, pair their output bits, and recompile.
theorem PEqualBQP.Outside.R_end_12_1 :
    (∀ (x1 : Type) (x2 x3 x4 : x1 → PEqualBQP.UniformLanguages.Word) (x5 : Bool → Bool),
      PEqualBQP.UniformLanguages.PolyTransduces x2 x3 → PEqualBQP.UniformLanguages.PolyTransduces (fun (x7
      : x1) => List.map x5 (x2 x7)) x4 → PEqualBQP.UniformLanguages.PolyTransduces x2 fun (x8 : x1) =>
      PEqualBQP.UniformLanguages.field (List.length (x3 x8)) ++ x3 x8 ++ x4 x8) →
    (∀ (x1 : Type) (x2 : x1 → PEqualBQP.UniformLanguages.Word) (x3 : (x3 : x1) →
      PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.Nand (List.length (x2 x3))),
      PEqualBQP.UniformLanguages.PolyTransduces (fun (x4 : x1) => PEqualBQP.UniformLanguages.field
      (List.length (x2 x4)) ++ x2 x4 ++ (x3 x4).code fun {x5 : ℕ} => PEqualBQP.UniformLanguages.Nand.code)
      fun (x4 : x1) => [Decidable.decide (PEqualBQP.UniformLanguages.runNand (x3 x4).gates
      (PEqualBQP.UniformLanguages.initial (x2 x4) (x3 x4).ancillas) (x3 x4).output = (1 : Fin (2 : ℕ)))]) →
    (∀ (x1 : Type) (x2 x3 x4 : x1 → PEqualBQP.UniformLanguages.Word),
      PEqualBQP.UniformLanguages.PolyTransduces x2 x3 → PEqualBQP.UniformLanguages.PolyTransduces x3 x4 →
      PEqualBQP.UniformLanguages.PolyTransduces x2 x4) →
    (∀ (x1 : PEqualBQP.UniformLanguages.Word → Bool), (PEqualBQP.UniformLanguages.PolyTransduces (fun (x2
      : PEqualBQP.UniformLanguages.Word) => x2) fun (x2 : PEqualBQP.UniformLanguages.Word) => [x1 x2]) → ∃
      (x3 : (x3 : ℕ) → PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.Nand x3),
      (PEqualBQP.UniformLanguages.Uniform x3 fun {x4 : ℕ} => PEqualBQP.UniformLanguages.Nand.code) ∧
      PEqualBQP.UniformLanguages.PolySize x3 ∧ (∀ (x4 : ℕ), PEqualBQP.UniformLanguages.Fresh (x3 x4)) ∧ ∀
      (x4 : PEqualBQP.UniformLanguages.Word), PEqualBQP.UniformLanguages.answer x3 x4 = if x1 x4 =
      Bool.true then (1 : Fin (2 : ℕ)) else (0 : Fin (2 : ℕ))) →
    (∀ L₁ L₂ : PEqualBQP.UniformLanguages.DecisionLanguage, L₁ ∈ PEqualBQP.UniformLanguages.UniformNand →
      L₂ ∈ PEqualBQP.UniformLanguages.UniformNand → L₁ ⊓ L₂ ∈ PEqualBQP.UniformLanguages.UniformNand) := by
  intro pair evaluate compose compileBit
  have both {ι : Type} (a b : ι → Bool) :
      PolyTransduces (fun i => field 1 ++ [a i] ++ [b i]) (fun i => [a i && b i]) := by
    -- Skip the delimiter. Leave b untouched if a is true, otherwise overwrite it.
    let machine : Machine 4 := fun q c =>
      if q.val = 0 then some (1, .move .right) else
      if q.val = 1 then some (2, .move .right) else
      if q.val = 2 then some (if c = some true then 4 else 3, .move .right) else
      if q.val = 3 then some (4, .write (some false)) else none
    refine ⟨4,machine,4,0,fun i => ?_⟩
    let z : TM0.Cfg (Option Bool) (Fin 5) :=
      ⟨4,⟨some (a i && b i),ListBlank.mk [some (a i),some false,some true],ListBlank.mk []⟩⟩
    refine ⟨z,?_,rfl,rfl⟩
    dsimp only [z]
    cases a i
    · exact ⟨⟨⟨4,rfl⟩,le_rfl⟩⟩
    · exact ⟨⟨⟨3,rfl⟩,show 3 ≤ 4 by decide⟩⟩

  have classical : UniformNand ⊆ P := by
    rintro L ⟨F,uniform,_,_,correct⟩
    refine ⟨fun x => decide (answer F x = 1),?_,fun x => by
      simpa only [decide_eq_true_eq] using correct x⟩
    have copy : PolyTransduces (id : Word → Word) id := by
      refine ⟨0,fun _ _ => none,0,0,fun x => ?_⟩
      exact ⟨_,⟨StateTransition.EvalsToInTime.refl _ _⟩,rfl,Tape.mk'_right₀ _ _⟩
    have generate : PolyTransduces (fun x : Word => x.map (fun _ => true))
        (fun x => (F x.length).code Nand.code) := by
      obtain ⟨s,M,c,k,run⟩ := uniform
      refine ⟨s,M,c,k,fun x => ?_⟩
      simpa only [List.map_const'] using run x.length
    exact compose Word id _ _ (pair Word id id _ (fun _ => true) copy generate)
      (evaluate Word id (fun x => F x.length))
  intro L K hl hk
  obtain ⟨f,hf,ef⟩ := classical hl
  obtain ⟨g,hg,eg⟩ := classical hk
  have joined := pair Word id (fun x => [f x]) (fun x => [g x]) id hf
    (by simp only [id_eq,List.map_id_fun]; exact hg)
  have andBit := compose Word id _ _ joined (both f g)
  obtain ⟨F,u,b,fresh,ok⟩ := compileBit (fun x => f x && g x) andBit
  refine ⟨F,u,b,fresh,fun x => ?_⟩
  change (x ∈ L ∧ x ∈ K) ↔ _
  rw [ef,eg,ok]
  cases f x <;> cases g x <;> decide
