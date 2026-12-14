import PEqualBQP.Defs

theorem PEqualBQP.Outside.R_end_7_1 :
    (PEqualBQP.UniformLanguages.P ⊆
      {L | ∃ F : ∀ n, PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.Nand n,
        PEqualBQP.UniformLanguages.Uniform F PEqualBQP.UniformLanguages.Nand.code ∧
        ∀ x, x ∈ L ↔ PEqualBQP.UniformLanguages.answer F x = 1}) →
    (∀ F : ∀ n, PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.Nand n,
      PEqualBQP.UniformLanguages.Uniform F PEqualBQP.UniformLanguages.Nand.code →
      ∃ G : ∀ n, PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.Nand n,
        PEqualBQP.UniformLanguages.Uniform G PEqualBQP.UniformLanguages.Nand.code ∧
        PEqualBQP.UniformLanguages.PolySize G ∧
        (∀ n, PEqualBQP.UniformLanguages.Fresh (G n)) ∧
        PEqualBQP.UniformLanguages.answer G = PEqualBQP.UniformLanguages.answer F) →
    (PEqualBQP.UniformLanguages.P ⊆ PEqualBQP.UniformLanguages.UniformNand) := by
  intro hCompile hNormalize L hL
  obtain ⟨F, hF, hAccept⟩ := hCompile hL
  obtain ⟨G, hG, hSize, hFresh, hEq⟩ := hNormalize F hF
  refine ⟨G, hG, hSize, hFresh, ?_⟩
  intro x
  rw [hEq]
  exact hAccept x
