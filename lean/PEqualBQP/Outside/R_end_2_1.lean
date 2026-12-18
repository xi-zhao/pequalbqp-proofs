import PEqualBQP.Defs

theorem PEqualBQP.Outside.R_end_2_1 :
    (∀ f : PEqualBQP.UniformLanguages.Word → Bool,
      PEqualBQP.UniformLanguages.PolyTransduces
        (fun x : PEqualBQP.UniformLanguages.Word => x) (fun x => [f x]) →
      ∃ F : ∀ n, PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.Nand n,
        PEqualBQP.UniformLanguages.Uniform F PEqualBQP.UniformLanguages.Nand.code ∧
        PEqualBQP.UniformLanguages.PolySize F ∧
        (∀ n, PEqualBQP.UniformLanguages.Fresh (F n)) ∧
        ∀ x, PEqualBQP.UniformLanguages.answer F x = if f x then 1 else 0) →
    (∀ F : ∀ n, PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.QGate n,
      PEqualBQP.UniformLanguages.Uniform F PEqualBQP.UniformLanguages.QGate.code →
      PEqualBQP.UniformLanguages.PolySize F →
      (∀ x, PEqualBQP.UniformLanguages.acceptance F x ≤ (1 : ℝ) / 3 ∨
            (2 : ℝ) / 3 ≤ PEqualBQP.UniformLanguages.acceptance F x) →
      ∃ G : ∀ n, PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.QGate n,
        PEqualBQP.UniformLanguages.Uniform G PEqualBQP.UniformLanguages.QGate.code ∧
        PEqualBQP.UniformLanguages.PolySize G ∧
        ∀ x,
          ((2 : ℝ) / 3 ≤ PEqualBQP.UniformLanguages.acceptance F x →
            (3 : ℝ) / 4 ≤ PEqualBQP.UniformLanguages.acceptance G x) ∧
          (PEqualBQP.UniformLanguages.acceptance F x ≤ (1 : ℝ) / 3 →
            PEqualBQP.UniformLanguages.acceptance G x ≤ (1 : ℝ) / 4)) →
    (∀ G : ∀ n, PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.QGate n,
      PEqualBQP.UniformLanguages.Uniform G PEqualBQP.UniformLanguages.QGate.code →
      PEqualBQP.UniformLanguages.PolySize G →
      (∀ x, PEqualBQP.UniformLanguages.acceptance G x ≤ (1 : ℝ) / 4 ∨
            (3 : ℝ) / 4 ≤ PEqualBQP.UniformLanguages.acceptance G x) →
      ∃ H : ∀ n, PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.Nand n,
        PEqualBQP.UniformLanguages.Uniform H PEqualBQP.UniformLanguages.Nand.code ∧
        PEqualBQP.UniformLanguages.PolySize H ∧
        (∀ n, PEqualBQP.UniformLanguages.Fresh (H n)) ∧
        ∀ x,
          ((3 : ℝ) / 4 ≤ PEqualBQP.UniformLanguages.acceptance G x →
            PEqualBQP.UniformLanguages.answer H x = 1) ∧
          (PEqualBQP.UniformLanguages.acceptance G x ≤ (1 : ℝ) / 4 →
            PEqualBQP.UniformLanguages.answer H x = 0)) →
    (∀ H : ∀ n, PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.Nand n,
      PEqualBQP.UniformLanguages.Uniform H PEqualBQP.UniformLanguages.Nand.code →
      PEqualBQP.UniformLanguages.PolySize H →
      (∀ n, PEqualBQP.UniformLanguages.Fresh (H n)) →
      PEqualBQP.UniformLanguages.PolyTransduces
        (fun x : PEqualBQP.UniformLanguages.Word => x)
        (fun x => [decide (PEqualBQP.UniformLanguages.answer H x = 1)])) →
    (PEqualBQP.UniformLanguages.P = PEqualBQP.UniformLanguages.BQP) := by
  intro hCompile hAmp hSim hEval
  apply Set.Subset.antisymm
  · rintro L ⟨f, hf, hL⟩
    obtain ⟨F, hFUnif, hFSize, hFFresh, hFAns⟩ := hCompile f hf
    apply PEqualBQP.UniformLanguages.uniformNand_subset_BQP
    refine ⟨F, hFUnif, hFSize, hFFresh, ?_⟩
    intro x
    rw [hL x, hFAns x]
    cases f x <;> simp
  · rintro L ⟨F, hFUnif, hFSize, hFAcc⟩
    have hFGap : ∀ x, PEqualBQP.UniformLanguages.acceptance F x ≤ (1 : ℝ) / 3 ∨
        (2 : ℝ) / 3 ≤ PEqualBQP.UniformLanguages.acceptance F x := by
      intro x
      by_cases hx : x ∈ L
      · exact Or.inr ((hFAcc x).1 hx)
      · exact Or.inl ((hFAcc x).2 hx)
    obtain ⟨G, hGUnif, hGSize, hGAcc⟩ := hAmp F hFUnif hFSize hFGap
    have hGGap : ∀ x, PEqualBQP.UniformLanguages.acceptance G x ≤ (1 : ℝ) / 4 ∨
        (3 : ℝ) / 4 ≤ PEqualBQP.UniformLanguages.acceptance G x := by
      intro x
      by_cases hx : x ∈ L
      · exact Or.inr ((hGAcc x).1 ((hFAcc x).1 hx))
      · exact Or.inl ((hGAcc x).2 ((hFAcc x).2 hx))
    obtain ⟨H, hHUnif, hHSize, hHFresh, hHAns⟩ := hSim G hGUnif hGSize hGGap
    refine ⟨fun x => decide (PEqualBQP.UniformLanguages.answer H x = 1),
      hEval H hHUnif hHSize hHFresh, ?_⟩
    intro x
    constructor
    · intro hx
      simp [(hHAns x).1 ((hGAcc x).1 ((hFAcc x).1 hx))]
    · intro hdec
      by_contra hx
      have h0 : PEqualBQP.UniformLanguages.answer H x = 0 :=
        (hHAns x).2 ((hGAcc x).2 ((hFAcc x).2 hx))
      have h1 : PEqualBQP.UniformLanguages.answer H x = 1 := of_decide_eq_true hdec
      rw [h0] at h1
      exact absurd h1 (by decide)
