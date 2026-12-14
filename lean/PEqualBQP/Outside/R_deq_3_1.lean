import PEqualBQP.Defs

theorem PEqualBQP.Outside.R_deq_3_1 :
    (∀ (n : ℕ) (C : PEqualBQP.Circuit n),
      let P : Set (PEqualBQP.Op n) := {A | ∃ (a b : PEqualBQP.Bits n) (s : Bool),
        A = Matrix.of fun x y =>
          if x = y + a then
            (if PEqualBQP.dot a b then Complex.I else 1) *
            (if PEqualBQP.dot b y = s then 1 else -1)
          else 0}
      let R : Set (PEqualBQP.Op n) := {U | ∃ A ∈ P,
        U = ((1 + PEqualBQP.omega) / 2) • (1 : PEqualBQP.Op n) +
          ((1 - PEqualBQP.omega) / 2) • A}
      ∃ (L : List (PEqualBQP.Op n)) (K : PEqualBQP.Op n),
        L.length = PEqualBQP.Circuit.tCount C ∧
        (∀ A ∈ L, A ∈ R) ∧
        (∀ A ∈ P, ∃ B ∈ P, K * A = B * K) ∧
        PEqualBQP.Circuit.mat C = L.prod * K) →
    (let P : Set (PEqualBQP.Op 3) := {A | ∃ (a b : PEqualBQP.Bits 3) (s : Bool),
        A = Matrix.of fun x y =>
          if x = y + a then
            (if PEqualBQP.dot a b then Complex.I else 1) *
            (if PEqualBQP.dot b y = s then 1 else -1)
          else 0}
     let R : Set (PEqualBQP.Op 3) := {U | ∃ A ∈ P,
        U = ((1 + PEqualBQP.omega) / 2) • (1 : PEqualBQP.Op 3) +
          ((1 - PEqualBQP.omega) / 2) • A}
     ∀ (L : List (PEqualBQP.Op 3)) (K : PEqualBQP.Op 3),
       L.length ≤ 6 →
       (∀ A ∈ L, A ∈ R) →
       (∀ A ∈ P, ∃ B ∈ P, K * A = B * K) →
       ∀ x : PEqualBQP.Bits 3,
         L.prod * K ≠ Matrix.diagonal (fun y => if y = x then -1 else 1)) →
    (∀ C : PEqualBQP.Circuit 3, PEqualBQP.Circuit.mat C = PEqualBQP.ccz → 7 ≤ PEqualBQP.Circuit.tCount C) := by
  intro hnormal hexclude C hC
  obtain ⟨L, K, hlen, hrot, hpauli, hmat⟩ := hnormal 3 C
  by_contra h
  have hshort : L.length ≤ 6 := by omega
  apply hexclude L K hshort hrot hpauli (fun _ => 1)
  exact hmat.symm.trans hC
