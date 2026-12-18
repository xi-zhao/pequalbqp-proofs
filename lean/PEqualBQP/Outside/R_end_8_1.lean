import PEqualBQP.Defs

open PEqualBQP PEqualBQP.UniformLanguages in
theorem PEqualBQP.Outside.R_end_8_1 :
    (∀ F : ∀ n, Program QGate n, Uniform F QGate.code →
      PolyTransduces (id : Word → Word)
        (fun x => field x.length ++ x ++ (F x.length).code QGate.code)) →
    (∀ (ι : Type) (x : ι → Word) (C : ∀ i, Program QGate (x i).length),
      ∃ m : ι → ℕ,
        PolyTransduces (fun i => field (x i).length ++ x i ++ (C i).code QGate.code)
          (fun i => field (m i)) ∧
        ∀ i, |(m i : ℝ) / 12 -
          probOne (C i).output (runQ (C i).gates (ket (initial (x i) (C i).ancillas)))| < 1 / 12) →
    (∀ (ι : Type) (a b : ι → Word) (m : ι → ℕ),
      PolyTransduces a b → PolyTransduces b (fun i => field (m i)) →
      PolyTransduces a (fun i => field (m i))) →
    (∀ (ι : Type) (a : ι → Word) (m : ι → ℕ),
      PolyTransduces a (fun i => field (m i)) →
      PolyTransduces a (fun i => [decide (6 ≤ m i)])) →
    PEqualBQP.UniformLanguages.BQP ⊆ PEqualBQP.UniformLanguages.P := by
  intro hPair hEstimate hCompose hThreshold L hL
  obtain ⟨F, hFu, -, hF⟩ := hL
  obtain ⟨m, hm, happrox⟩ := hEstimate Word id (fun x => F x.length)
  have hc := hCompose Word id _ m (hPair F hFu) hm
  refine ⟨fun x => decide (6 ≤ m x), hThreshold Word id m hc, fun x => ?_⟩
  have ha : |(m x : ℝ) / 12 - acceptance F x| < 1 / 12 := happrox x
  rw [abs_lt] at ha
  obtain ⟨ha₁, ha₂⟩ := ha
  simp only [decide_eq_true_eq]
  constructor
  · intro hx
    have hp := (hF x).1 hx
    have h7 : (7 : ℝ) < m x := by linarith
    have h7' : 7 < m x := by exact_mod_cast h7
    omega
  · intro h6
    by_contra hx
    have hp := (hF x).2 hx
    have h6' : (6 : ℝ) ≤ m x := by exact_mod_cast h6
    linarith
