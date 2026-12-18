import PEqualBQP.Defs

open PEqualBQP PEqualBQP.UniformLanguages in
theorem PEqualBQP.Outside.R_end_1_1 :
    (∀ (s : ℕ) (M : Machine s) (c k : ℕ) (f : Word → Bool),
      (∀ x : Word, OutputsWithin M x [f x] (c * (x.length + 1) ^ k)) →
      ∃ F : ∀ n, Program Nand n, Uniform F Nand.code ∧ PolySize F ∧
        ∀ x : Word, (answer F x = 1 ↔ f x = true)) →
    (∀ F : ∀ n, Program Nand n, Uniform F Nand.code → PolySize F →
      ∃ G : ∀ n, Program Nand n, Uniform G Nand.code ∧ PolySize G ∧
        ∀ x : Word,
          (G x.length).gates.foldl (fun v g => g.toggle v) (initial x (G x.length).ancillas)
              (G x.length).output = answer F x ∧
          ∀ i, i ≠ (G x.length).output →
            (G x.length).gates.foldl (fun v g => g.toggle v) (initial x (G x.length).ancillas) i =
              initial x (G x.length).ancillas i) →
    (∀ G : ∀ n, Program Nand n, Uniform G Nand.code → PolySize G →
      ∃ gs : ∀ n, List (QGate (n + (G n).ancillas)),
        Uniform (fun n => (⟨(G n).ancillas, (G n).output, gs n⟩ : Program QGate n)) QGate.code ∧
        PolySize (fun n => (⟨(G n).ancillas, (G n).output, gs n⟩ : Program QGate n)) ∧
        (∀ n, ∀ g ∈ gs n, ∀ h : Nand (n + (G n).ancillas), g ≠ QGate.rnand h) ∧
        ∀ n (v : Bits (n + (G n).ancillas)),
          runQ (gs n) (ket v) = ket ((G n).gates.foldl (fun v g => g.toggle v) v)) →
    (∀ (L : DecisionLanguage) (Q : ∀ n, Program QGate n), Uniform Q QGate.code → PolySize Q →
      (∀ x : Word, ∃ y : Bits (x.length + (Q x.length).ancillas),
        runQ (Q x.length).gates (ket (initial x (Q x.length).ancillas)) = ket y ∧
          (x ∈ L ↔ y (Q x.length).output = 1)) →
      L ∈ BQP) →
    PEqualBQP.UniformLanguages.P ⊆ PEqualBQP.UniformLanguages.BQP := by
  intro hTableau hBennett hCliffordT hExact L hL
  obtain ⟨f, ⟨s, M, c, k, hM⟩, hf⟩ := hL
  obtain ⟨F, hFu, hFs, hFa⟩ := hTableau s M c k f (fun x => hM x)
  obtain ⟨G, hGu, hGs, hG⟩ := hBennett F hFu hFs
  obtain ⟨gs, hQu, hQs, -, hrun⟩ := hCliffordT G hGu hGs
  refine hExact L _ hQu hQs (fun x => ⟨_, hrun x.length (initial x (G x.length).ancillas), ?_⟩)
  change x ∈ L ↔
    (G x.length).gates.foldl (fun v g => g.toggle v) (initial x (G x.length).ancillas)
      (G x.length).output = 1
  rw [(hG x).1]
  exact (hf x).trans (hFa x).symm
