import PEqualBQP.Defs

theorem PEqualBQP.Outside.R_end_3_1 :
    (∀ L : PEqualBQP.UniformLanguages.DecisionLanguage,
      (∀ x : PEqualBQP.UniformLanguages.Word,
        x ∈ L ↔
          ∃ d : ℕ, 1 < d ∧
            d ≤ List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (List.take (x.length / 2) x) ∧
            d ∣ List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (List.drop (x.length / 2) x)) →
      ∃ F : ∀ n, PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.QGate n,
        PEqualBQP.UniformLanguages.Uniform F PEqualBQP.UniformLanguages.QGate.code ∧
        PEqualBQP.UniformLanguages.PolySize F ∧
        ∃ c k : ℕ, ∀ x : PEqualBQP.UniformLanguages.Word,
          (x ∈ L → (1 : ℝ) ≤ ((c * (x.length + 1) ^ k : ℕ) : ℝ) *
            PEqualBQP.UniformLanguages.acceptance F x) ∧
          (x ∉ L → PEqualBQP.UniformLanguages.acceptance F x = 0)) →
    (∀ (L : PEqualBQP.UniformLanguages.DecisionLanguage)
        (F : ∀ n, PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.QGate n),
      PEqualBQP.UniformLanguages.Uniform F PEqualBQP.UniformLanguages.QGate.code →
      PEqualBQP.UniformLanguages.PolySize F →
      (∃ c k : ℕ, ∀ x : PEqualBQP.UniformLanguages.Word,
        (x ∈ L → (1 : ℝ) ≤ ((c * (x.length + 1) ^ k : ℕ) : ℝ) *
          PEqualBQP.UniformLanguages.acceptance F x) ∧
        (x ∉ L → PEqualBQP.UniformLanguages.acceptance F x = 0)) →
      L ∈ PEqualBQP.UniformLanguages.BQP) →
    (∀ L : PEqualBQP.UniformLanguages.DecisionLanguage,
      L ∈ PEqualBQP.UniformLanguages.P →
      ∃ F : ∀ n, PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.Nand n,
        PEqualBQP.UniformLanguages.PolySize F ∧
        ∀ x : PEqualBQP.UniformLanguages.Word,
          x ∈ L ↔ PEqualBQP.UniformLanguages.answer F x = 1) →
    (∀ L : PEqualBQP.UniformLanguages.DecisionLanguage,
      (∀ x : PEqualBQP.UniformLanguages.Word,
        x ∈ L ↔
          ∃ d : ℕ, 1 < d ∧
            d ≤ List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (List.take (x.length / 2) x) ∧
            d ∣ List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (List.drop (x.length / 2) x)) →
      ∀ F : ∀ n, PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.Nand n,
        PEqualBQP.UniformLanguages.PolySize F →
        ∃ x : PEqualBQP.UniformLanguages.Word,
          ¬ (x ∈ L ↔ PEqualBQP.UniformLanguages.answer F x = 1)) →
    (PEqualBQP.UniformLanguages.P ≠ PEqualBQP.UniformLanguages.BQP) := by
  intro hShor hAmp hPPoly hLower hEq
  let L : PEqualBQP.UniformLanguages.DecisionLanguage :=
    {x |
      ∃ d : ℕ, 1 < d ∧
        d ≤ List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (List.take (x.length / 2) x) ∧
        d ∣ List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (List.drop (x.length / 2) x)}
  have hLdef : ∀ x : PEqualBQP.UniformLanguages.Word,
      x ∈ L ↔
        ∃ d : ℕ, 1 < d ∧
          d ≤ List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (List.take (x.length / 2) x) ∧
          d ∣ List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (List.drop (x.length / 2) x) :=
    fun _ => Iff.rfl
  obtain ⟨F, hFUnif, hFSize, hFAcc⟩ := hShor L hLdef
  have hBQP : L ∈ PEqualBQP.UniformLanguages.BQP := hAmp L F hFUnif hFSize hFAcc
  have hP : L ∈ PEqualBQP.UniformLanguages.P := hEq.symm ▸ hBQP
  obtain ⟨G, hGSize, hGAcc⟩ := hPPoly L hP
  obtain ⟨x, hx⟩ := hLower L hLdef G hGSize
  exact hx (hGAcc x)
