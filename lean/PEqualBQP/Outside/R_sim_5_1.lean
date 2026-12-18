import PEqualBQP.Defs

theorem PEqualBQP.Outside.R_sim_5_1 :
    (∀ (g : PEqualBQP.Gate 1) (v : PEqualBQP.Amp 1), g.isT = false →
      (v 0 = 0 ∨ v 1 = 0 ∨ v 1 ^ 4 = v 0 ^ 4) →
      ((g.mat).mulVec v 0 = 0 ∨ (g.mat).mulVec v 1 = 0 ∨
        (g.mat).mulVec v 1 ^ 4 = (g.mat).mulVec v 0 ^ 4)) →
    (∀ (C : PEqualBQP.Circuit 1) (v : PEqualBQP.Amp 1),
      (C.mat).mulVec v = C.foldl (fun w g => (g.mat).mulVec w) v) →
    (∀ ψ : PEqualBQP.Amp 1, PEqualBQP.StabRankLE ψ 1 →
      ∃ (c : ℂ) (φ : PEqualBQP.Amp 1), PEqualBQP.IsStabilizerState φ ∧ ψ = c • φ) →
    (∀ (c : ℂ) (φ : PEqualBQP.Amp 1), (φ 0 = 0 ∨ φ 1 = 0 ∨ φ 1 ^ 4 = φ 0 ^ 4) →
      PEqualBQP.magicT 1 ≠ c • φ) →
    ¬ PEqualBQP.StabRankLE (PEqualBQP.magicT 1) 1 := by
  intro h1 h2 h3 h4 hS
  obtain ⟨c, φ, ⟨C, hC, hφ⟩, hψ⟩ := h3 _ hS
  have key : ∀ (P : PEqualBQP.Amp 1 → Prop),
      (∀ (g : PEqualBQP.Gate 1) (w : PEqualBQP.Amp 1), g.isT = false → P w → P ((g.mat).mulVec w)) →
      ∀ (L : PEqualBQP.Circuit 1) (w : PEqualBQP.Amp 1), (∀ g ∈ L, g.isT = false) → P w →
        P (L.foldl (fun w g => (g.mat).mulVec w) w) := by
    intro P hP L
    induction L with
    | nil => intro w _ hw; exact hw
    | cons g L ih =>
      intro w hL hw
      exact ih _ (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')) (hP g w (hL g (by simp)) hw)
  have h0 : (PEqualBQP.ket0 1) 0 = 0 ∨ (PEqualBQP.ket0 1) 1 = 0 ∨
      (PEqualBQP.ket0 1) 1 ^ 4 = (PEqualBQP.ket0 1) 0 ^ 4 := by
    refine Or.inr (Or.inl ?_)
    show (if (1 : PEqualBQP.Bits 1) = 0 then (1 : ℂ) else 0) = 0
    exact if_neg (fun h => absurd (congrFun h 0) (by decide))
  have hInv := key (fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 1 ^ 4 = u 0 ^ 4)
    (fun g w hg hw => h1 g w hg hw) C (PEqualBQP.ket0 1) hC h0
  have hout : φ = C.foldl (fun w g => (g.mat).mulVec w) (PEqualBQP.ket0 1) := by
    rw [hφ]
    exact h2 C (PEqualBQP.ket0 1)
  rw [← hout] at hInv
  exact h4 c φ hInv hψ
