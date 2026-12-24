import PEqualBQP.Defs

open PEqualBQP.UniformLanguages

theorem PEqualBQP.Outside.L_child_833adf4ca7c27812f88a9adb68c7197fc3e5c04f66cd406d95c2ee07ded1cff5 :
    ∀ (x1 : PEqualBQP.UniformLanguages.DecisionLanguage) (x2 : (x2 : ℕ) →
      PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.QGate x2),
      (PEqualBQP.UniformLanguages.Uniform x2 fun {x3 : ℕ} => PEqualBQP.UniformLanguages.QGate.code) →
      PEqualBQP.UniformLanguages.PolySize x2 → (∀ (x5 : PEqualBQP.UniformLanguages.Word), ∃ (x6 :
      PEqualBQP.Bits (List.length x5 + (x2 (List.length x5)).ancillas)), PEqualBQP.UniformLanguages.runQ
      (x2 (List.length x5)).gates (PEqualBQP.ket (PEqualBQP.UniformLanguages.initial x5 (x2 (List.length
      x5)).ancillas)) = PEqualBQP.ket x6 ∧ (x5 ∈ x1 ↔ x6 (x2 (List.length x5)).output = (1 : Fin (2 :
      ℕ)))) → x1 ∈ PEqualBQP.UniformLanguages.BQP := by
  intro L F hUniform hSize hBasis
  refine ⟨F, hUniform, hSize, ?_⟩
  intro x
  obtain ⟨y, hy, hL⟩ := hBasis x
  have hprob : acceptance F x = if y (F x.length).output = 1 then 1 else 0 := by
    change probOne (F x.length).output
      (runQ (F x.length).gates (PEqualBQP.ket (initial x (F x.length).ancillas))) = _
    rw [hy, probOne_ket]
  constructor
  · intro hx
    rw [hprob, ite_eq_left (hL.mp hx)]
    norm_num
  · intro hx
    rw [hprob, ite_eq_right (mt hL.mpr hx)]
    norm_num
