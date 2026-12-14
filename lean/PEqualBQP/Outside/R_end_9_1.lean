import PEqualBQP.Defs

theorem PEqualBQP.Outside.R_end_9_1 :
    (∀ (ι : Type) (a b c : ι → PEqualBQP.UniformLanguages.Word) (f : Bool → Bool),
      PEqualBQP.UniformLanguages.PolyTransduces a b →
      PEqualBQP.UniformLanguages.PolyTransduces (fun i => (a i).map f) c →
      PEqualBQP.UniformLanguages.PolyTransduces a
        (fun i => PEqualBQP.UniformLanguages.field (b i).length ++ b i ++ c i)) →
    (∀ (ι : Type) (x : ι → PEqualBQP.UniformLanguages.Word)
        (C : ∀ i, PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.Nand (x i).length),
      PEqualBQP.UniformLanguages.PolyTransduces
        (fun i => PEqualBQP.UniformLanguages.field (x i).length ++ x i ++
          (C i).code PEqualBQP.UniformLanguages.Nand.code)
        (fun i => [decide (PEqualBQP.UniformLanguages.runNand (C i).gates
          (PEqualBQP.UniformLanguages.initial (x i) (C i).ancillas) (C i).output = 1)])) →
    (∀ (ι : Type) (a b c : ι → PEqualBQP.UniformLanguages.Word),
      PEqualBQP.UniformLanguages.PolyTransduces a b →
      PEqualBQP.UniformLanguages.PolyTransduces b c →
      PEqualBQP.UniformLanguages.PolyTransduces a c) →
    (PEqualBQP.UniformLanguages.UniformNand ⊆ PEqualBQP.UniformLanguages.P) := by
  intro hpair heval hcomp
  rintro L ⟨F, uniform, _, _, accepts⟩
  refine ⟨fun x => decide (PEqualBQP.UniformLanguages.answer F x = 1), ?_, ?_⟩
  · have hid : PEqualBQP.UniformLanguages.PolyTransduces
        (id : PEqualBQP.UniformLanguages.Word → PEqualBQP.UniformLanguages.Word) id := by
      refine ⟨0, fun _ _ => none, 0, 0, fun x => ?_⟩
      exact ⟨_, ⟨StateTransition.EvalsToInTime.refl _ _⟩, rfl, Turing.Tape.mk'_right₀ _ _⟩
    have hgen : PEqualBQP.UniformLanguages.PolyTransduces
        (fun x : PEqualBQP.UniformLanguages.Word => x.map (fun _ => true))
        (fun x => (F x.length).code PEqualBQP.UniformLanguages.Nand.code) := by
      obtain ⟨s, M, c, k, hM⟩ := uniform
      refine ⟨s, M, c, k, fun x => ?_⟩
      simpa only [List.map_const'] using hM x.length
    have hp := hpair PEqualBQP.UniformLanguages.Word id id _ (fun _ => true) hid hgen
    have hv := heval PEqualBQP.UniformLanguages.Word id (fun x => F x.length)
    exact hcomp PEqualBQP.UniformLanguages.Word id _ _ hp hv
  · intro x
    simpa only [decide_eq_true_eq] using accepts x
