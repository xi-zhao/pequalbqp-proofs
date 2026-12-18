import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_end_6

open PEqualBQP
open PEqualBQP.UniformLanguages
open Turing

/-! ### Part 1: Complement NAND program construction and correctness -/

private def liftNand {w : ℕ} (g : Nand w) : Nand (w + 1) :=
  ⟨g.a.castSucc, g.b.castSucc, g.dst.castSucc,
    fun h => g.a_ne (Fin.castSucc_injective _ h),
    fun h => g.b_ne (Fin.castSucc_injective _ h)⟩

private theorem liftNand_code {w : ℕ} (g : Nand w) : (liftNand g).code = g.code := by
  rfl

private def notGate {n : ℕ} (C : Program Nand n) : Nand (n + (C.ancillas + 1)) :=
  ⟨C.output.castSucc, C.output.castSucc, Fin.last (n + C.ancillas),
    Fin.castSucc_ne_last _, Fin.castSucc_ne_last _⟩

private def negProg {n : ℕ} (C : Program Nand n) : Program Nand n :=
  ⟨C.ancillas + 1, Fin.last (n + C.ancillas), C.gates.map liftNand ++ [notGate C]⟩

private theorem negProg_polySize {F : ∀ n, Program Nand n} (hSize : PolySize F) :
    PolySize (fun n => negProg (F n)) := by
  rcases hSize with ⟨c, k, hck⟩
  refine ⟨c + 2, k, fun n => ?_⟩
  have h1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos _)
  have h2 : n + (negProg (F n)).ancillas + (negProg (F n)).gates.length =
      (n + (F n).ancillas + (F n).gates.length) + 2 := by
    simp [negProg]
    omega
  rw [h2]
  have h3 := hck n
  nlinarith

private theorem negProg_fresh {n : ℕ} {C : Program Nand n} (hF : Fresh C) :
    Fresh (negProg C) := by
  rcases hF with ⟨hwork, hpair⟩
  unfold Fresh negProg
  constructor
  · intro g hg
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with ⟨h, hh, rfl⟩ | rfl
    · exact hwork h hh
    · simp [notGate]
  · rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · rw [List.pairwise_map]
      exact hpair.imp fun hne heq => hne (Fin.castSucc_injective _ heq)
    · intro g hg h hh
      simp only [List.mem_map, List.mem_singleton] at hg hh
      rcases hg with ⟨g0, _, rfl⟩
      rcases hh with rfl
      exact Fin.castSucc_ne_last g0.dst

private theorem runNand_map_liftNand {w : ℕ} (gs : List (Nand w))
    (v : Bits w) (v' : Bits (w + 1)) (h : ∀ i : Fin w, v' i.castSucc = v i) :
    ∀ i : Fin w, runNand (gs.map liftNand) v' i.castSucc = runNand gs v i := by
  induction gs generalizing v v' with
  | nil => exact h
  | cons g gs ih =>
    intro i
    change runNand (gs.map liftNand) ((liftNand g).write v') i.castSucc =
      runNand gs (g.write v) i
    apply ih
    intro j
    by_cases hj : j = g.dst
    · subst hj
      simp [Nand.write, Nand.value, liftNand, h]
    · have hj' : j.castSucc ≠ g.dst.castSucc := fun heq => hj (Fin.castSucc_injective _ heq)
      simp [Nand.write, liftNand, hj, hj', h]

private theorem negProg_answer (F : ∀ n, Program Nand n) (x : Word) :
    answer (fun n => negProg (F n)) x = 1 ↔ answer F x ≠ 1 := by
  let C := F x.length
  let v0 : Bits (x.length + C.ancillas) := initial x C.ancillas
  let v0' : Bits (x.length + (C.ancillas + 1)) := initial x (C.ancillas + 1)
  have hinit : ∀ i : Fin (x.length + C.ancillas), v0' i.castSucc = v0 i := by
    intro i
    simp [v0, v0', initial]
  have hmid := runNand_map_liftNand C.gates v0 v0' hinit C.output
  have hans : answer (fun n => negProg (F n)) x =
      1 - answer F x * answer F x := by
    unfold answer
    simp only [negProg, runNand, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (notGate C).write (runNand (C.gates.map liftNand) v0') (Fin.last (x.length + C.ancillas)) =
      1 - runNand C.gates v0 C.output * runNand C.gates v0 C.output
    simp only [Nand.write, Nand.value, notGate, Function.update_self, hmid]
  rw [hans]
  have hbit : ∀ b : Fin 2, 1 - b * b = 1 ↔ b ≠ 1 := by decide
  exact hbit (answer F x)

private theorem negProg_code {n : ℕ} (C : Program Nand n) :
    (negProg C).code Nand.code =
      field (C.ancillas + 1) ++ field (n + C.ancillas) ++ field (C.gates.length + 1) ++
      C.gates.flatMap Nand.code ++ [false] ++ field C.output.val ++ field C.output.val ++
      field (n + C.ancillas) := by
  have hng : (notGate C).code = [false] ++ field C.output.val ++ field C.output.val ++ field (n + C.ancillas) := by
    simp [notGate, Nand.code, field]
  simp only [negProg, Program.code, List.flatMap_append, List.flatMap_map, liftNand_code,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_map,
    List.length_singleton, Fin.val_last, hng, List.append_assoc]

/-! ### Part 2: Generic TM0 reachability, scanning, Fintype lifting, and composition -/

private abbrev Sym := Option Bool

@[local simp] private theorem default_sym : (default : Sym) = none := rfl
@[local simp] private theorem default_sym_pair : (default : Sym × Sym) = (none, none) := rfl
@[local simp] private theorem listBlank_mk_none :
    ListBlank.mk [(none : Sym)] = ListBlank.mk [] :=
  Quotient.sound' (Or.inr ⟨1, rfl⟩)

private def ReachesIn {Q : Type} [Inhabited Q] (M : TM0.Machine Sym Q)
    (t : ℕ) (c₁ c₂ : TM0.Cfg Sym Q) : Prop :=
  (fun v => v.bind (TM0.step M))^[t] (some c₁) = some c₂

private theorem ReachesIn.refl {Q : Type} [Inhabited Q] (M : TM0.Machine Sym Q)
    (c : TM0.Cfg Sym Q) : ReachesIn M 0 c c := rfl

private theorem ReachesIn.single {Q : Type} [Inhabited Q] {M : TM0.Machine Sym Q}
    {c₁ c₂ : TM0.Cfg Sym Q} (h : TM0.step M c₁ = some c₂) :
    ReachesIn M 1 c₁ c₂ := by
  simpa [ReachesIn] using h

private theorem ReachesIn.trans {Q : Type} [Inhabited Q] {M : TM0.Machine Sym Q}
    {t₁ t₂ : ℕ} {c₁ c₂ c₃ : TM0.Cfg Sym Q}
    (h₁ : ReachesIn M t₁ c₁ c₂) (h₂ : ReachesIn M t₂ c₂ c₃) :
    ReachesIn M (t₁ + t₂) c₁ c₃ := by
  unfold ReachesIn at h₁ h₂ ⊢
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

private theorem ReachesIn.to_evals {Q : Type} [Inhabited Q] {M : TM0.Machine Sym Q}
    {t m : ℕ} {c₁ c₂ : TM0.Cfg Sym Q} (h : ReachesIn M t c₁ c₂) (hle : t ≤ m) :
    Nonempty (StateTransition.EvalsToInTime (TM0.step M) c₁ (some c₂) m) :=
  ⟨⟨⟨t, h⟩, hle⟩⟩

private theorem step_move {Q : Type} [Inhabited Q] {M : TM0.Machine Sym Q}
    {q q' : Q} {T : Tape Sym} {d : Dir}
    (h : M q T.head = some (q', .move d)) :
    TM0.step M ⟨q, T⟩ = some ⟨q', T.move d⟩ := by
  simp [TM0.step, h]

private theorem step_write {Q : Type} [Inhabited Q] {M : TM0.Machine Sym Q}
    {q q' : Q} {T : Tape Sym} {a : Sym}
    (h : M q T.head = some (q', .write a)) :
    TM0.step M ⟨q, T⟩ = some ⟨q', T.write a⟩ := by
  simp [TM0.step, h]

private theorem listBlank_cons_none_nil :
    ListBlank.cons (none : Sym) (ListBlank.mk []) = ListBlank.mk [] := by
  simp

private theorem tape_mk'_append_head (L R : ListBlank Sym) (a : Sym) (l : List Sym) :
    (Tape.mk' L (ListBlank.append (a :: l) R)).head = a := by
  simp [Tape.mk', ListBlank.append]

private theorem tape_mk'_append_move_right (L R : ListBlank Sym) (a : Sym) (l : List Sym) :
    (Tape.mk' L (ListBlank.append (a :: l) R)).move .right =
      Tape.mk' (L.cons a) (ListBlank.append l R) := by
  simp [Tape.move_right_mk', ListBlank.append]

private theorem tape_mk'_append_write (L R : ListBlank Sym) (a b : Sym) (l : List Sym) :
    (Tape.mk' L (ListBlank.append (a :: l) R)).write b =
      Tape.mk' L (ListBlank.append (b :: l) R) := by
  simp [Tape.write_mk', ListBlank.append]

private theorem tape_mk'_move_left_cons (L R : ListBlank Sym) (a : Sym) :
    (Tape.mk' (L.cons a) R).move .left = Tape.mk' L (R.cons a) := by
  simp [Tape.move_left_mk']

private theorem tape_mk'_move_left_nil (R : ListBlank Sym) :
    (Tape.mk' (ListBlank.mk []) R).move .left = Tape.mk' (ListBlank.mk []) (R.cons none) := by
  simp [Tape.move_left_mk']

private theorem listBlank_append_reverse_cons (l : List Sym) (a : Sym) (L : ListBlank Sym) :
    ListBlank.append l.reverse (L.cons a) = ListBlank.append (a :: l).reverse L := by
  rw [List.reverse_cons, ListBlank.append_assoc]
  rfl

private theorem reaches_scanRight {Q : Type} [Inhabited Q]
    (M : TM0.Machine Sym Q) (q : Q)
    (l : List Sym) (L R : ListBlank Sym)
    (hstep : ∀ x ∈ l, M q x = some (q, .move .right)) :
    ReachesIn M l.length
      ⟨q, Tape.mk' L (ListBlank.append l R)⟩
      ⟨q, Tape.mk' (ListBlank.append l.reverse L) R⟩ := by
  induction l generalizing L with
  | nil =>
    simpa [ListBlank.append] using ReachesIn.refl M ⟨q, Tape.mk' L R⟩
  | cons a l ih =>
    have h1 : ReachesIn M 1
        ⟨q, Tape.mk' L (ListBlank.append (a :: l) R)⟩
        ⟨q, Tape.mk' (L.cons a) (ListBlank.append l R)⟩ := by
      apply ReachesIn.single
      rw [← tape_mk'_append_move_right]
      exact step_move (by rw [tape_mk'_append_head]; exact hstep a List.mem_cons_self)
    have h2 := ih (L.cons a) (fun x hx => hstep x (List.mem_cons_of_mem _ hx))
    have h3 := h1.trans h2
    rw [listBlank_append_reverse_cons, Nat.add_comm] at h3
    exact h3

private theorem reaches_scanLeft {Q : Type} [Inhabited Q]
    (M : TM0.Machine Sym Q) (q : Q)
    (l : List Sym) (L R : ListBlank Sym)
    (hstep : ∀ x ∈ l, M q x = some (q, .move .left)) :
    ReachesIn M l.length
      ⟨q, (Tape.mk' (ListBlank.append l L) R).move .left⟩
      ⟨q, (Tape.mk' L (ListBlank.append l.reverse R)).move .left⟩ := by
  induction l generalizing R with
  | nil =>
    simpa [ListBlank.append] using ReachesIn.refl M ⟨q, (Tape.mk' L R).move .left⟩
  | cons a l ih =>
    have hstart : (Tape.mk' (ListBlank.append (a :: l) L) R).move .left =
        Tape.mk' (ListBlank.append l L) (R.cons a) := by
      simp [ListBlank.append, Tape.move_left_mk']
    have h1 : ReachesIn M 1
        ⟨q, (Tape.mk' (ListBlank.append (a :: l) L) R).move .left⟩
        ⟨q, (Tape.mk' (ListBlank.append l L) (R.cons a)).move .left⟩ := by
      apply ReachesIn.single
      rw [hstart]
      exact step_move (by simpa using hstep a List.mem_cons_self)
    have h2 := ih (R.cons a) (fun x hx => hstep x (List.mem_cons_of_mem _ hx))
    have h3 := h1.trans h2
    rw [listBlank_append_reverse_cons, Nat.add_comm] at h3
    exact h3

private theorem polyTransduces_of_finite_machine {ι Q : Type} [Finite Q] [Inhabited Q]
    (M : TM0.Machine Sym Q) (input out : ι → Word) (c k : ℕ)
    (h : ∀ i, ∃ z : TM0.Cfg Sym Q,
      (∃ t ≤ c * ((input i).length + 1) ^ k,
        ReachesIn M t (TM0.init ((input i).map some)) z) ∧
      TM0.step M z = none ∧ z.Tape.right₀ = ListBlank.mk ((out i).map some)) :
    PolyTransduces input out := by
  obtain ⟨N, ⟨e0⟩⟩ := Finite.exists_equiv_fin Q
  cases N with
  | zero => exact Fin.elim0 (e0 default)
  | succ s =>
    let e : Q ≃ Fin (s + 1) := e0.trans (Equiv.swap (e0 default) 0)
    have he0 : e default = 0 := by
      simp [e]
    let M' : Machine s := fun q a => (M (e.symm q) a).map fun p => (e p.1, p.2)
    have hstep : ∀ cfg : TM0.Cfg Sym Q,
        TM0.step M' ⟨e cfg.q, cfg.Tape⟩ =
          (TM0.step M cfg).map fun cfg' => ⟨e cfg'.q, cfg'.Tape⟩ := by
      intro ⟨q, T⟩
      simp only [TM0.step, M', Equiv.symm_apply_apply]
      cases M q T.head with
      | none => rfl
      | some p => rfl
    have hiter : ∀ (t : ℕ) (c₁ c₂ : TM0.Cfg Sym Q),
        ReachesIn M t c₁ c₂ → ReachesIn M' t ⟨e c₁.q, c₁.Tape⟩ ⟨e c₂.q, c₂.Tape⟩ := by
      intro t
      induction t with
      | zero =>
        intro c₁ c₂ hr
        simp only [ReachesIn, Function.iterate_zero_apply, Option.some.injEq] at hr ⊢
        rw [hr]
      | succ t ih =>
        intro c₁ c₂ hr
        unfold ReachesIn at hr ⊢
        rw [Function.iterate_succ_apply] at hr ⊢
        cases hs : TM0.step M c₁ with
        | none =>
          simp only [Option.bind_some, hs] at hr
          have hnone : ∀ m, (fun v : Option (TM0.Cfg Sym Q) => v.bind (TM0.step M))^[m] none = none := by
            intro m
            induction m with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
          rw [hnone] at hr
          cases hr
        | some mid =>
          simp only [Option.bind_some, hs] at hr
          have hs' : TM0.step M' ⟨e c₁.q, c₁.Tape⟩ = some ⟨e mid.q, mid.Tape⟩ := by
            rw [hstep, hs]
            rfl
          simp only [Option.bind_some, hs']
          exact ih mid c₂ hr
    refine ⟨s, M', c, k, fun i => ?_⟩
    rcases h i with ⟨z, ⟨t, hle, hreach⟩, hhalt, hright⟩
    have hinit : (⟨e (TM0.init ((input i).map some) : TM0.Cfg Sym Q).q,
        (TM0.init ((input i).map some) : TM0.Cfg Sym Q).Tape⟩ : TM0.Cfg Sym (Fin (s + 1))) =
        TM0.init ((input i).map some) := by
      change (⟨e default, Tape.mk₁ ((input i).map some)⟩ : TM0.Cfg Sym (Fin (s + 1))) =
        ⟨0, Tape.mk₁ ((input i).map some)⟩
      rw [he0]
    have hreach' := hiter t _ z hreach
    rw [hinit] at hreach'
    refine ⟨⟨e z.q, z.Tape⟩, hreach'.to_evals hle, ?_, hright⟩
    rw [hstep, hhalt]
    rfl

private inductive SeqState (Q₁ Q₂ : Type)
  | inl (q : Q₁)
  | inr (q : Q₂)

private instance {Q₁ Q₂ : Type} [Inhabited Q₁] : Inhabited (SeqState Q₁ Q₂) :=
  ⟨.inl default⟩

private instance {Q₁ Q₂ : Type} [Finite Q₁] [Finite Q₂] : Finite (SeqState Q₁ Q₂) :=
  Finite.of_injective (fun | .inl q => Sum.inl q | .inr q => Sum.inr q) (by
    intro x y h
    cases x <;> cases y <;> simp at h <;> simp_all)

private def seqMachine {Q₁ Q₂ : Type} [Inhabited Q₁] [Inhabited Q₂]
    (M₁ : TM0.Machine Sym Q₁) (M₂ : TM0.Machine Sym Q₂) :
    TM0.Machine Sym (SeqState Q₁ Q₂) :=
  fun q a =>
    match q with
    | .inl q₁ =>
      match M₁ q₁ a with
      | some (q₁', act) => some (.inl q₁', act)
      | none => some (.inr default, .write a)
    | .inr q₂ => (M₂ q₂ a).map fun p => (.inr p.1, p.2)

private theorem seqMachine_left {Q₁ Q₂ : Type} [Inhabited Q₁] [Inhabited Q₂]
    (M₁ : TM0.Machine Sym Q₁) (M₂ : TM0.Machine Sym Q₂) :
    ∀ (t : ℕ) (c₁ c₂ : TM0.Cfg Sym Q₁),
      ReachesIn M₁ t c₁ c₂ →
      ReachesIn (seqMachine M₁ M₂) t ⟨.inl c₁.q, c₁.Tape⟩ ⟨.inl c₂.q, c₂.Tape⟩
  | 0, c₁, c₂, h => by
    simp only [ReachesIn, Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    rw [h]
  | t + 1, c₁, c₂, h => by
    unfold ReachesIn at h ⊢
    rw [Function.iterate_succ_apply] at h ⊢
    cases hs : TM0.step M₁ c₁ with
    | none =>
      simp only [Option.bind_some, hs] at h
      have hnone : ∀ m, (fun v : Option (TM0.Cfg Sym Q₁) => v.bind (TM0.step M₁))^[m] none = none := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
      rw [hnone] at h
      cases h
    | some mid =>
      simp only [Option.bind_some, hs] at h
      have hs' : TM0.step (seqMachine M₁ M₂) ⟨.inl c₁.q, c₁.Tape⟩ = some ⟨.inl mid.q, mid.Tape⟩ := by
        simp only [TM0.step, Option.map_eq_some_iff] at hs ⊢
        rcases hs with ⟨⟨q', act⟩, hm, rfl⟩
        exact ⟨(.inl q', act), by simp [seqMachine, hm], by cases act <;> rfl⟩
      simp only [Option.bind_some, hs']
      exact seqMachine_left M₁ M₂ t mid c₂ h

private theorem seqMachine_right {Q₁ Q₂ : Type} [Inhabited Q₁] [Inhabited Q₂]
    (M₁ : TM0.Machine Sym Q₁) (M₂ : TM0.Machine Sym Q₂) :
    ∀ (t : ℕ) (c₁ c₂ : TM0.Cfg Sym Q₂),
      ReachesIn M₂ t c₁ c₂ →
      ReachesIn (seqMachine M₁ M₂) t ⟨.inr c₁.q, c₁.Tape⟩ ⟨.inr c₂.q, c₂.Tape⟩
  | 0, c₁, c₂, h => by
    simp only [ReachesIn, Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    rw [h]
  | t + 1, c₁, c₂, h => by
    unfold ReachesIn at h ⊢
    rw [Function.iterate_succ_apply] at h ⊢
    cases hs : TM0.step M₂ c₁ with
    | none =>
      simp only [Option.bind_some, hs] at h
      have hnone : ∀ m, (fun v : Option (TM0.Cfg Sym Q₂) => v.bind (TM0.step M₂))^[m] none = none := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
      rw [hnone] at h
      cases h
    | some mid =>
      simp only [Option.bind_some, hs] at h
      have hs' : TM0.step (seqMachine M₁ M₂) ⟨.inr c₁.q, c₁.Tape⟩ = some ⟨.inr mid.q, mid.Tape⟩ := by
        simp only [TM0.step, Option.map_eq_some_iff] at hs ⊢
        rcases hs with ⟨⟨q', act⟩, hm, rfl⟩
        exact ⟨(.inr q', act), by simp [seqMachine, hm], by cases act <;> rfl⟩
      simp only [Option.bind_some, hs']
      exact seqMachine_right M₁ M₂ t mid c₂ h

/-! ### Part 3: Stage A — simulate M on track 1 while preserving n on track 2, output field n ++ out -/

private def encPair (p : Sym × Sym) : List Sym := [p.1, p.2]
private def encPairRev (p : Sym × Sym) : List Sym := [p.2, p.1]

private def encList (l : List (Sym × Sym)) : List Sym := l.flatMap encPair
private def encListRev (l : List (Sym × Sym)) : List Sym := l.flatMap encPairRev

private theorem encList_nil : encList [] = [] := rfl
private theorem encList_cons (p : Sym × Sym) (l : List (Sym × Sym)) :
    encList (p :: l) = p.1 :: p.2 :: encList l := rfl
private theorem encList_append (l₁ l₂ : List (Sym × Sym)) :
    encList (l₁ ++ l₂) = encList l₁ ++ encList l₂ := List.flatMap_append ..

private theorem encListRev_nil : encListRev [] = [] := rfl
private theorem encListRev_cons (p : Sym × Sym) (l : List (Sym × Sym)) :
    encListRev (p :: l) = p.2 :: p.1 :: encListRev l := rfl
private theorem encListRev_append (l₁ l₂ : List (Sym × Sym)) :
    encListRev (l₁ ++ l₂) = encListRev l₁ ++ encListRev l₂ := List.flatMap_append ..

private theorem encList_reverse (l : List (Sym × Sym)) :
    (encList l).reverse = encListRev l.reverse := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp [encList_cons, encListRev_append, encListRev_cons, encListRev_nil, ih]

private theorem encList_replicate_true (n : ℕ) :
    encList (List.replicate n (some true, some true)) = List.replicate (2 * n) (some true) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, encList_cons, ih]
    have h2 : 2 * (n + 1) = (2 * n) + 2 := by omega
    rw [h2, List.replicate_succ, List.replicate_succ]

private def encTape (T : Tape (Sym × Sym)) : Tape Sym :=
  Tape.mk'
    (T.left.flatMap encPairRev ⟨2, rfl⟩)
    (T.right₀.flatMap encPair ⟨2, rfl⟩)

private theorem encTape_mk₂ (ll rr : List (Sym × Sym)) :
    encTape (Tape.mk₂ ll rr) =
      Tape.mk' (ListBlank.mk (encListRev ll)) (ListBlank.mk (encList rr)) := by
  simp [encTape, Tape.mk₂, encList, encListRev]

private theorem encTape_head (T : Tape (Sym × Sym)) :
    (encTape T).head = T.head.1 := by
  simp [encTape, Tape.right₀, ListBlank.cons_flatMap, encPair]

private theorem encTape_write_fst (T : Tape (Sym × Sym)) (a' : Sym) :
    (encTape T).write a' = encTape (T.write (a', T.head.2)) := by
  rcases T with ⟨⟨a, b⟩, L, R⟩
  simp [encTape, Tape.write, Tape.right₀, Tape.mk', ListBlank.cons_flatMap,
    encPair, ListBlank.append]

private theorem encTape_move_right_once (T : Tape (Sym × Sym)) :
    (encTape T).move .right =
      Tape.mk' ((T.left.flatMap encPairRev ⟨2, rfl⟩).cons T.head.1)
        ((T.right.flatMap encPair ⟨2, rfl⟩).cons T.head.2) := by
  rcases T with ⟨⟨a, b⟩, L, R⟩
  simp [encTape, Tape.right₀, ListBlank.cons_flatMap, encPair, ListBlank.append,
    Tape.move_right_mk']

private theorem encTape_move_right_twice (T : Tape (Sym × Sym)) :
    ((encTape T).move .right).move .right = encTape (T.move .right) := by
  rcases T with ⟨⟨a, b⟩, L, R⟩
  simp [encTape, Tape.move, Tape.right₀, Tape.mk', ListBlank.cons_flatMap, encPair, encPairRev,
    ListBlank.append]

private theorem encTape_move_left_once (T : Tape (Sym × Sym)) :
    (encTape T).move .left =
      Tape.mk' ((T.left.tail.flatMap encPairRev ⟨2, rfl⟩).cons T.left.head.1)
        ((T.right₀.flatMap encPair ⟨2, rfl⟩).cons T.left.head.2) := by
  rcases T with ⟨⟨a, b⟩, L, R⟩
  have hflat : L.flatMap encPairRev ⟨2, rfl⟩ =
      ((L.tail.flatMap encPairRev ⟨2, rfl⟩).cons L.head.1).cons L.head.2 := by
    have h : (L.tail.cons L.head).flatMap encPairRev ⟨2, rfl⟩ = L.flatMap encPairRev ⟨2, rfl⟩ :=
      congrArg (fun x : ListBlank (Sym × Sym) => x.flatMap encPairRev ⟨2, rfl⟩)
        (ListBlank.cons_head_tail L)
    rw [← h, ListBlank.cons_flatMap]
    rfl
  simp only [encTape, Tape.move_left_mk', hflat, ListBlank.head_cons, ListBlank.tail_cons]

private theorem encTape_move_left_twice (T : Tape (Sym × Sym)) :
    ((encTape T).move .left).move .left = encTape (T.move .left) := by
  rw [encTape_move_left_once]
  rcases T with ⟨⟨a, b⟩, L, R⟩
  simp [encTape, Tape.move, Tape.right₀, Tape.mk', ListBlank.cons_flatMap, encPair,
    ListBlank.append]

private theorem encTape_write_snd_after_right (T : Tape (Sym × Sym)) (b' : Sym) :
    (((encTape T).move .right).write b').move .left = encTape (T.write (T.head.1, b')) := by
  rw [encTape_move_right_once]
  rcases T with ⟨⟨a, b⟩, L, R⟩
  simp [encTape, Tape.write, Tape.right₀, Tape.move, Tape.mk', ListBlank.cons_flatMap, encPair,
    ListBlank.append]

private theorem encTape_write_snd_after_left (T : Tape (Sym × Sym)) (b' : Sym) :
    (((encTape T).move .left).write b').move .left =
      encTape ((T.move .left).write ((T.move .left).head.1, b')) := by
  rw [encTape_move_left_once]
  rcases T with ⟨⟨a, b⟩, L, R⟩
  simp [encTape, Tape.move, Tape.write, Tape.right₀, Tape.mk', ListBlank.cons_flatMap, encPair,
    ListBlank.append]

private inductive StateA (s : ℕ)
  | start
  | initZeroWrite
  | initZeroBack
  | dblScanL
  | dblScanRT
  | dblScanRF
  | dblFixF
  | dblFixFL
  | dblRewind
  | sim (q : Fin (s + 1))
  | simR1 (q : Fin (s + 1))
  | simR2 (q : Fin (s + 1))
  | simMark (q : Fin (s + 1))
  | simBack (q : Fin (s + 1))
  | clearLCheck
  | clearLRead2
  | clearLErase
  | nScan1
  | nScan2
  | nEmitTrueStep
  | goSep1 (b inN : Bool)
  | goSep2 (b inN : Bool)
  | emitOut (b inN : Bool)
  | retOut (inN : Bool)
  | retS1 (inN : Bool)
  | retS2 (inN : Bool)
  | outScan1
  | outScan2
  | outEmitStep1 (b : Bool)
  | outEmitStep2 (b : Bool)
  | haltA

private instance (s : ℕ) : Inhabited (StateA s) := ⟨.start⟩

@[local simp] private theorem default_stateA {s : ℕ} : (default : StateA s) = .start := rfl

private instance (s : ℕ) : Finite (StateA s) := by
  let f : StateA s → Fin 31 × Fin (s + 1) × Bool × Bool := fun
    | .start => (0, 0, false, false)
    | .initZeroWrite => (1, 0, false, false)
    | .initZeroBack => (2, 0, false, false)
    | .dblScanL => (3, 0, false, false)
    | .dblScanRT => (4, 0, false, false)
    | .dblScanRF => (5, 0, false, false)
    | .dblFixF => (6, 0, false, false)
    | .dblFixFL => (7, 0, false, false)
    | .dblRewind => (8, 0, false, false)
    | .sim q => (9, q, false, false)
    | .simR1 q => (10, q, false, false)
    | .simR2 q => (11, q, false, false)
    | .simMark q => (12, q, false, false)
    | .simBack q => (13, q, false, false)
    | .clearLCheck => (14, 0, false, false)
    | .clearLRead2 => (15, 0, false, false)
    | .clearLErase => (16, 0, false, false)
    | .nScan1 => (17, 0, false, false)
    | .nScan2 => (18, 0, false, false)
    | .nEmitTrueStep => (19, 0, false, false)
    | .goSep1 b inN => (20, 0, b, inN)
    | .goSep2 b inN => (21, 0, b, inN)
    | .emitOut b inN => (22, 0, b, inN)
    | .retOut inN => (23, 0, false, inN)
    | .retS1 inN => (24, 0, false, inN)
    | .retS2 inN => (25, 0, false, inN)
    | .outScan1 => (26, 0, false, false)
    | .outScan2 => (27, 0, false, false)
    | .outEmitStep1 b => (28, 0, b, false)
    | .outEmitStep2 b => (29, 0, b, false)
    | .haltA => (30, 0, false, false)
  let g : Fin 31 × Fin (s + 1) × Bool × Bool → StateA s := fun
    | (⟨0, _⟩, _, _, _) => .start
    | (⟨1, _⟩, _, _, _) => .initZeroWrite
    | (⟨2, _⟩, _, _, _) => .initZeroBack
    | (⟨3, _⟩, _, _, _) => .dblScanL
    | (⟨4, _⟩, _, _, _) => .dblScanRT
    | (⟨5, _⟩, _, _, _) => .dblScanRF
    | (⟨6, _⟩, _, _, _) => .dblFixF
    | (⟨7, _⟩, _, _, _) => .dblFixFL
    | (⟨8, _⟩, _, _, _) => .dblRewind
    | (⟨9, _⟩, q, _, _) => .sim q
    | (⟨10, _⟩, q, _, _) => .simR1 q
    | (⟨11, _⟩, q, _, _) => .simR2 q
    | (⟨12, _⟩, q, _, _) => .simMark q
    | (⟨13, _⟩, q, _, _) => .simBack q
    | (⟨14, _⟩, _, _, _) => .clearLCheck
    | (⟨15, _⟩, _, _, _) => .clearLRead2
    | (⟨16, _⟩, _, _, _) => .clearLErase
    | (⟨17, _⟩, _, _, _) => .nScan1
    | (⟨18, _⟩, _, _, _) => .nScan2
    | (⟨19, _⟩, _, _, _) => .nEmitTrueStep
    | (⟨20, _⟩, _, b, inN) => .goSep1 b inN
    | (⟨21, _⟩, _, b, inN) => .goSep2 b inN
    | (⟨22, _⟩, _, b, inN) => .emitOut b inN
    | (⟨23, _⟩, _, _, inN) => .retOut inN
    | (⟨24, _⟩, _, _, inN) => .retS1 inN
    | (⟨25, _⟩, _, _, inN) => .retS2 inN
    | (⟨26, _⟩, _, _, _) => .outScan1
    | (⟨27, _⟩, _, _, _) => .outScan2
    | (⟨28, _⟩, _, b, _) => .outEmitStep1 b
    | (⟨29, _⟩, _, b, _) => .outEmitStep2 b
    | (⟨30, _⟩, _, _, _) => .haltA
    | _ => .start
  exact Finite.of_injective f (Function.LeftInverse.injective (g := g) (fun x => by cases x <;> rfl))

private def machA {s : ℕ} (M : Machine s) : TM0.Machine Sym (StateA s)
  | .start, none => some (.initZeroWrite, .move .right)
  | .start, some true => some (.dblScanL, .write (some false))
  | .start, some false => none
  | .initZeroWrite, _ => some (.initZeroBack, .write (some false))
  | .initZeroBack, _ => some (.sim 0, .move .left)
  | .dblScanL, none => some (.dblScanRT, .write (some true))
  | .dblScanL, some _ => some (.dblScanL, .move .left)
  | .dblScanRT, some true => some (.dblScanRT, .move .right)
  | .dblScanRT, some false => some (.dblScanRF, .move .right)
  | .dblScanRT, none => none
  | .dblScanRF, some false => some (.dblScanRF, .move .right)
  | .dblScanRF, some true => some (.dblScanL, .write (some false))
  | .dblScanRF, none => some (.dblFixF, .move .left)
  | .dblFixF, some false => some (.dblFixFL, .write (some true))
  | .dblFixF, some true => some (.dblRewind, .move .left)
  | .dblFixF, none => some (.sim 0, .move .right)
  | .dblFixFL, _ => some (.dblFixF, .move .left)
  | .dblRewind, none => some (.sim 0, .move .right)
  | .dblRewind, some _ => some (.dblRewind, .move .left)
  | .sim q, a =>
    match M q a with
    | some (q', .write a') => some (.sim q', .write a')
    | some (q', .move .right) => some (.simR1 q', .move .right)
    | some (q', .move .left) => some (.simMark q', .move .left)
    | none => some (.clearLRead2, .move .left)
  | .simR1 q, _ => some (.simR2 q, .move .right)
  | .simR2 q, _ => some (.simMark q, .move .right)
  | .simMark q, none => some (.simBack q, .write (some false))
  | .simMark q, some _ => some (.sim q, .move .left)
  | .simBack q, _ => some (.sim q, .move .left)
  | .clearLCheck, _ => some (.clearLRead2, .move .left)
  | .clearLRead2, none => some (.nScan1, .move .right)
  | .clearLRead2, some _ => some (.clearLErase, .move .left)
  | .clearLErase, _ => some (.clearLCheck, .write none)
  | .nScan1, _ => some (.nScan2, .move .right)
  | .nScan2, some false => some (.nScan1, .move .right)
  | .nScan2, some true => some (.nEmitTrueStep, .write (some false))
  | .nScan2, none => some (.emitOut false false, .move .right)
  | .nEmitTrueStep, _ => some (.goSep1 true true, .move .right)
  | .goSep1 b inN, _ => some (.goSep2 b inN, .move .right)
  | .goSep2 b inN, none => some (.emitOut b inN, .move .right)
  | .goSep2 b inN, some _ => some (.goSep1 b inN, .move .right)
  | .emitOut b inN, none => some (.retOut inN, .write (some b))
  | .emitOut b inN, some _ => some (.emitOut b inN, .move .right)
  | .retOut inN, none => some (.retS1 inN, .move .left)
  | .retOut inN, some _ => some (.retOut inN, .move .left)
  | .retS1 inN, _ => some (.retS2 inN, .move .left)
  | .retS2 inN, none => some (if inN then .nScan1 else .outScan1, .move .right)
  | .retS2 inN, some _ => some (.retS1 inN, .move .left)
  | .outScan1, none => some (.outScan2, .move .right)
  | .outScan1, some b => some (.outEmitStep1 b, .write none)
  | .outScan2, none => some (.haltA, .move .right)
  | .outScan2, some _ => some (.outScan1, .move .right)
  | .outEmitStep1 b, _ => some (.outEmitStep2 b, .move .right)
  | .outEmitStep2 b, _ => some (.goSep1 b false, .move .right)
  | .haltA, _ => none

/-! #### Stage A, Phase 1: Doubling 1^n to initial 2-track tape -/

private def initVirtual (n : ℕ) : List (Sym × Sym) :=
  match n with
  | 0 => [(none, some false)]
  | m + 1 => List.replicate (m + 1) (some true, some true)

private theorem dblScanRF_step {s : ℕ} (M : Machine s) (i r : ℕ) :
    ReachesIn (machA M) (4 * i + 5)
      ⟨.dblScanRF, Tape.mk'
        (ListBlank.mk (List.replicate i (some false) ++ List.replicate i (some true)))
        (ListBlank.mk (some true :: List.replicate r (some true)))⟩
      ⟨.dblScanRF, Tape.mk'
        (ListBlank.mk (List.replicate (i + 1) (some false) ++ List.replicate (i + 1) (some true)))
        (ListBlank.mk (List.replicate r (some true)))⟩ := by
  have h1 : ReachesIn (machA M) 1
      ⟨.dblScanRF, Tape.mk'
        (ListBlank.mk (List.replicate i (some false) ++ List.replicate i (some true)))
        (ListBlank.mk (some true :: List.replicate r (some true)))⟩
      ⟨.dblScanL, Tape.mk'
        (ListBlank.mk (List.replicate i (some false) ++ List.replicate i (some true)))
        (ListBlank.mk (some false :: List.replicate r (some true)))⟩ := by
    apply ReachesIn.single
    have hw : (Tape.mk'
          (ListBlank.mk (List.replicate i (some false) ++ List.replicate i (some true)))
          (ListBlank.mk (some true :: List.replicate r (some true)))).write (some false) =
        Tape.mk'
          (ListBlank.mk (List.replicate i (some false) ++ List.replicate i (some true)))
          (ListBlank.mk (some false :: List.replicate r (some true))) := by
      simp [Tape.write_mk']
    rw [← hw]
    exact step_write (by simp [machA, Tape.mk'])
  have h2_start :
      Tape.mk'
        (ListBlank.mk (List.replicate i (some false) ++ List.replicate i (some true)))
        (ListBlank.mk (some false :: List.replicate r (some true))) =
      (Tape.mk'
        (ListBlank.append (some false :: (List.replicate i (some false) ++ List.replicate i (some true)))
          (ListBlank.mk []))
        (ListBlank.mk (List.replicate r (some true)))).move .left := by
    simp [ListBlank.append, Tape.move_left_mk']
  have h2 := reaches_scanLeft (machA M) .dblScanL
    (some false :: (List.replicate i (some false) ++ List.replicate i (some true)))
    (ListBlank.mk []) (ListBlank.mk (List.replicate r (some true))) (by
      intro x hx
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
  rw [← h2_start] at h2
  have hrev : (some false :: (List.replicate i (some false) ++ List.replicate i (some true))).reverse =
      List.replicate i (some true) ++ List.replicate (i + 1) (some false) := by
    simp [List.replicate_succ', List.append_assoc]
  rw [hrev] at h2
  have h2_end :
      (Tape.mk' (ListBlank.mk [])
        (ListBlank.append (List.replicate i (some true) ++ List.replicate (i + 1) (some false))
          (ListBlank.mk (List.replicate r (some true))))).move .left =
      Tape.mk' (ListBlank.mk [])
        (ListBlank.mk (none :: (List.replicate i (some true) ++
          List.replicate (i + 1) (some false) ++ List.replicate r (some true)))) := by
    simp [ListBlank.append_mk, Tape.move_left_mk', List.append_assoc]
  rw [h2_end] at h2
  have h3 : ReachesIn (machA M) 1
      ⟨.dblScanL, Tape.mk' (ListBlank.mk [])
        (ListBlank.mk (none :: (List.replicate i (some true) ++
          List.replicate (i + 1) (some false) ++ List.replicate r (some true))))⟩
      ⟨.dblScanRT, Tape.mk' (ListBlank.mk [])
        (ListBlank.append (List.replicate (i + 1) (some true))
          (ListBlank.mk (some false :: (List.replicate i (some false) ++ List.replicate r (some true)))))⟩ := by
    apply ReachesIn.single
    have : (Tape.mk' (ListBlank.mk [])
        (ListBlank.mk (none :: (List.replicate i (some true) ++
          List.replicate (i + 1) (some false) ++ List.replicate r (some true))))).write (some true) =
        Tape.mk' (ListBlank.mk [])
        (ListBlank.append (List.replicate (i + 1) (some true))
          (ListBlank.mk (some false :: (List.replicate i (some false) ++ List.replicate r (some true))))) := by
      simp [Tape.write_mk', ListBlank.append_mk, List.replicate_succ, List.append_assoc]
    rw [← this]
    exact step_write (by simp [machA, Tape.mk'])
  have h4 := reaches_scanRight (machA M) .dblScanRT
    (List.replicate (i + 1) (some true)) (ListBlank.mk [])
    (ListBlank.mk (some false :: (List.replicate i (some false) ++ List.replicate r (some true))))
    (by intro x hx; rw [List.mem_replicate] at hx; rw [hx.2]; rfl)
  simp only [List.reverse_replicate, ListBlank.append_mk, List.append_nil, List.length_replicate] at h4
  have h5 : ReachesIn (machA M) 1
      ⟨.dblScanRT, Tape.mk' (ListBlank.mk (List.replicate (i + 1) (some true)))
        (ListBlank.mk (some false :: (List.replicate i (some false) ++ List.replicate r (some true))))⟩
      ⟨.dblScanRF, Tape.mk' (ListBlank.mk (some false :: List.replicate (i + 1) (some true)))
        (ListBlank.mk (List.replicate i (some false) ++ List.replicate r (some true)))⟩ := by
    apply ReachesIn.single
    have : (Tape.mk' (ListBlank.mk (List.replicate (i + 1) (some true)))
        (ListBlank.mk (some false :: (List.replicate i (some false) ++ List.replicate r (some true))))).move .right =
        Tape.mk' (ListBlank.mk (some false :: List.replicate (i + 1) (some true)))
        (ListBlank.mk (List.replicate i (some false) ++ List.replicate r (some true))) := by
      simp [Tape.move_right_mk']
    rw [← this]
    exact step_move (by simp [machA, Tape.mk'])
  have h6 := reaches_scanRight (machA M) .dblScanRF
    (List.replicate i (some false))
    (ListBlank.mk (some false :: List.replicate (i + 1) (some true)))
    (ListBlank.mk (List.replicate r (some true)))
    (by intro x hx; rw [List.mem_replicate] at hx; rw [hx.2]; rfl)
  simp only [List.reverse_replicate, ListBlank.append_mk, List.length_replicate] at h6
  have happ : List.replicate i (some false) ++ (some false :: List.replicate (i + 1) (some true)) =
      List.replicate (i + 1) (some false) ++ List.replicate (i + 1) (some true) := by
    have hrep : List.replicate (i + 1) (some false) = List.replicate i (some false) ++ [some false] :=
      List.replicate_succ'
    rw [hrep, List.append_assoc]
    rfl
  rw [happ] at h6
  have h3' : ReachesIn (machA M) 1
      ⟨.dblScanL, Tape.mk' (ListBlank.mk [])
        (ListBlank.mk (none :: (List.replicate i (some true) ++
          List.replicate (i + 1) (some false) ++ List.replicate r (some true))))⟩
      ⟨.dblScanRT, Tape.mk' (ListBlank.mk [])
        (ListBlank.mk (List.replicate (i + 1) (some true) ++
          (some false :: (List.replicate i (some false) ++ List.replicate r (some true)))))⟩ := by
    simpa [ListBlank.append_mk] using h3
  have htot := (((((h1.trans h2).trans h3').trans h4).trans h5).trans h6)
  have hlen : 1 + (some false :: (List.replicate i (some false) ++ List.replicate i (some true))).length +
      1 + (i + 1) + 1 + i = 4 * i + 5 := by
    simp
    omega
  rwa [hlen] at htot

private theorem dblScanRF_loop {s : ℕ} (M : Machine s) (r : ℕ) :
    ∀ i : ℕ, ∃ t ≤ r * (4 * (i + r) + 5),
      ReachesIn (machA M) t
        ⟨.dblScanRF, Tape.mk'
          (ListBlank.mk (List.replicate i (some false) ++ List.replicate i (some true)))
          (ListBlank.mk (List.replicate r (some true)))⟩
        ⟨.dblScanRF, Tape.mk'
          (ListBlank.mk (List.replicate (i + r) (some false) ++ List.replicate (i + r) (some true)))
          (ListBlank.mk [])⟩ := by
  induction r with
  | zero =>
    intro i
    exact ⟨0, by omega, by simpa using ReachesIn.refl (machA M) _⟩
  | succ r ih =>
    intro i
    have h1 := dblScanRF_step M i r
    rcases ih (i + 1) with ⟨t2, ht2, h2⟩
    have heq : i + 1 + r = i + (r + 1) := by omega
    rw [heq] at h2 ht2
    refine ⟨(4 * i + 5) + t2, ?_, h1.trans h2⟩
    have : 4 * i + 5 ≤ 4 * (i + (r + 1)) + 5 := by omega
    nlinarith

private theorem dblFixF_loop {s : ℕ} (M : Machine s) (k : ℕ) :
    ∀ (L : ListBlank Sym) (m : ℕ),
      ReachesIn (machA M) (2 * k)
        ⟨.dblFixF, (Tape.mk' (ListBlank.append (List.replicate k (some false)) L)
          (ListBlank.mk (List.replicate m (some true)))).move .left⟩
        ⟨.dblFixF, (Tape.mk' L (ListBlank.mk (List.replicate (m + k) (some true)))).move .left⟩ := by
  induction k with
  | zero =>
    intro L m
    simpa [ListBlank.append] using ReachesIn.refl (machA M) _
  | succ k ih =>
    intro L m
    have hstart : (Tape.mk' (ListBlank.append (List.replicate (k + 1) (some false)) L)
          (ListBlank.mk (List.replicate m (some true)))).move .left =
        Tape.mk' (ListBlank.append (List.replicate k (some false)) L)
          (ListBlank.mk (some false :: List.replicate m (some true))) := by
      simp [List.replicate_succ, ListBlank.append, Tape.move_left_mk']
    have h1 : ReachesIn (machA M) 1
        ⟨.dblFixF, (Tape.mk' (ListBlank.append (List.replicate (k + 1) (some false)) L)
          (ListBlank.mk (List.replicate m (some true)))).move .left⟩
        ⟨.dblFixFL, Tape.mk' (ListBlank.append (List.replicate k (some false)) L)
          (ListBlank.mk (List.replicate (m + 1) (some true)))⟩ := by
      apply ReachesIn.single
      rw [hstart]
      have hw : (Tape.mk' (ListBlank.append (List.replicate k (some false)) L)
          (ListBlank.mk (some false :: List.replicate m (some true)))).write (some true) =
          Tape.mk' (ListBlank.append (List.replicate k (some false)) L)
          (ListBlank.mk (List.replicate (m + 1) (some true))) := by
        simp [Tape.write_mk', List.replicate_succ]
      rw [← hw]
      exact step_write (by simp [machA, Tape.mk'])
    have h2 : ReachesIn (machA M) 1
        ⟨.dblFixFL, Tape.mk' (ListBlank.append (List.replicate k (some false)) L)
          (ListBlank.mk (List.replicate (m + 1) (some true)))⟩
        ⟨.dblFixF, (Tape.mk' (ListBlank.append (List.replicate k (some false)) L)
          (ListBlank.mk (List.replicate (m + 1) (some true)))).move .left⟩ := by
      apply ReachesIn.single
      exact step_move (by simp [machA])
    have h3 := ih L (m + 1)
    have htot := (h1.trans h2).trans h3
    have hlen : 1 + 1 + 2 * k = 2 * (k + 1) := by omega
    have hm : m + 1 + k = m + (k + 1) := by omega
    rw [hlen, hm] at htot
    exact htot

private theorem stageA_phase1 {s : ℕ} (M : Machine s) (n : ℕ) :
    ∃ t ≤ 4 * n * n + 8 * n + 10,
      ReachesIn (machA M) t
        (TM0.init ((List.replicate n true).map some))
        ⟨.sim 0, encTape (Tape.mk₂ [] (initVirtual n))⟩ := by
  cases n with
  | zero =>
    refine ⟨3, by omega, ?_⟩
    have h1 : ReachesIn (machA M) 1
        (TM0.init ([] : List Sym))
        ⟨.initZeroWrite, Tape.mk' (ListBlank.mk []) (ListBlank.mk [])⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk₁ ([] : List Sym)).move .right =
          Tape.mk' (ListBlank.mk []) (ListBlank.mk []) := by
        simp [Tape.mk₁, Tape.mk₂, Tape.move_right_mk']
      rw [← hm]
      exact step_move (by simp [Tape.mk₁, Tape.mk₂, machA, Tape.mk'])
    have h2 : ReachesIn (machA M) 1
        ⟨.initZeroWrite, Tape.mk' (ListBlank.mk []) (ListBlank.mk [])⟩
        ⟨.initZeroBack, Tape.mk' (ListBlank.mk []) (ListBlank.mk [some false])⟩ := by
      apply ReachesIn.single
      have hw : (Tape.mk' (ListBlank.mk []) (ListBlank.mk [])).write (some false) =
          Tape.mk' (ListBlank.mk []) (ListBlank.mk [some false]) := by
        simp [Tape.write_mk']
      rw [← hw]
      exact step_write (by simp [machA])
    have h3 : ReachesIn (machA M) 1
        ⟨.initZeroBack, Tape.mk' (ListBlank.mk []) (ListBlank.mk [some false])⟩
        ⟨.sim 0, encTape (Tape.mk₂ [] (initVirtual 0))⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk' (ListBlank.mk []) (ListBlank.mk [some false])).move .left =
          encTape (Tape.mk₂ [] (initVirtual 0)) := by
        simp [encTape_mk₂, initVirtual, encList, encListRev, encPair, Tape.move_left_mk']
      rw [← hm]
      exact step_move (by simp [machA])
    exact (h1.trans h2).trans h3
  | succ m =>
    have hmap : (List.replicate (m + 1) true).map some =
        some true :: List.replicate m (some true) := by
      simp [List.replicate_succ]
    have hstart1 : ReachesIn (machA M) 1
        (TM0.init ((List.replicate (m + 1) true).map some))
        ⟨.dblScanL, Tape.mk' (ListBlank.mk [])
          (ListBlank.mk (some false :: List.replicate m (some true)))⟩ := by
      apply ReachesIn.single
      rw [hmap]
      have hw : (Tape.mk₁ (some true :: List.replicate m (some true))).write (some false) =
          Tape.mk' (ListBlank.mk []) (ListBlank.mk (some false :: List.replicate m (some true))) := by
        simp [Tape.mk₁, Tape.mk₂, Tape.write_mk']
      rw [← hw]
      exact step_write (by simp [Tape.mk₁, Tape.mk₂, machA, Tape.mk'])
    have hstart2 : ReachesIn (machA M) 1
        ⟨.dblScanL, Tape.mk' (ListBlank.mk [])
          (ListBlank.mk (some false :: List.replicate m (some true)))⟩
        ⟨.dblScanL, Tape.mk' (ListBlank.mk [])
          (ListBlank.mk (none :: some false :: List.replicate m (some true)))⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk' (ListBlank.mk [])
          (ListBlank.mk (some false :: List.replicate m (some true)))).move .left =
          Tape.mk' (ListBlank.mk [])
          (ListBlank.mk (none :: some false :: List.replicate m (some true))) := by
        simp [Tape.move_left_mk']
      rw [← hm]
      exact step_move (by simp [machA, Tape.mk'])
    have hstart3 : ReachesIn (machA M) 1
        ⟨.dblScanL, Tape.mk' (ListBlank.mk [])
          (ListBlank.mk (none :: some false :: List.replicate m (some true)))⟩
        ⟨.dblScanRT, Tape.mk' (ListBlank.mk [])
          (ListBlank.mk (some true :: some false :: List.replicate m (some true)))⟩ := by
      apply ReachesIn.single
      have hw : (Tape.mk' (ListBlank.mk [])
          (ListBlank.mk (none :: some false :: List.replicate m (some true)))).write (some true) =
          Tape.mk' (ListBlank.mk [])
          (ListBlank.mk (some true :: some false :: List.replicate m (some true))) := by
        simp [Tape.write_mk']
      rw [← hw]
      exact step_write (by simp [machA, Tape.mk'])
    have hstart4 : ReachesIn (machA M) 1
        ⟨.dblScanRT, Tape.mk' (ListBlank.mk [])
          (ListBlank.mk (some true :: some false :: List.replicate m (some true)))⟩
        ⟨.dblScanRT, Tape.mk' (ListBlank.mk [some true])
          (ListBlank.mk (some false :: List.replicate m (some true)))⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk' (ListBlank.mk [])
          (ListBlank.mk (some true :: some false :: List.replicate m (some true)))).move .right =
          Tape.mk' (ListBlank.mk [some true])
          (ListBlank.mk (some false :: List.replicate m (some true))) := by
        simp [Tape.move_right_mk']
      rw [← hm]
      exact step_move (by simp [machA, Tape.mk'])
    have hstart5 : ReachesIn (machA M) 1
        ⟨.dblScanRT, Tape.mk' (ListBlank.mk [some true])
          (ListBlank.mk (some false :: List.replicate m (some true)))⟩
        ⟨.dblScanRF, Tape.mk'
          (ListBlank.mk (List.replicate 1 (some false) ++ List.replicate 1 (some true)))
          (ListBlank.mk (List.replicate m (some true)))⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk' (ListBlank.mk [some true])
          (ListBlank.mk (some false :: List.replicate m (some true)))).move .right =
          Tape.mk' (ListBlank.mk (List.replicate 1 (some false) ++ List.replicate 1 (some true)))
          (ListBlank.mk (List.replicate m (some true))) := by
        simp [Tape.move_right_mk']
      rw [← hm]
      exact step_move (by simp [machA, Tape.mk'])
    rcases dblScanRF_loop M m 1 with ⟨tloop, htloop, hloop⟩
    have hm1 : 1 + m = m + 1 := by omega
    rw [hm1] at hloop htloop
    have hend1 : ReachesIn (machA M) 1
        ⟨.dblScanRF, Tape.mk'
          (ListBlank.mk (List.replicate (m + 1) (some false) ++ List.replicate (m + 1) (some true)))
          (ListBlank.mk [])⟩
        ⟨.dblFixF, (Tape.mk'
          (ListBlank.append (List.replicate (m + 1) (some false))
            (ListBlank.mk (List.replicate (m + 1) (some true))))
          (ListBlank.mk (List.replicate 0 (some true)))).move .left⟩ := by
      apply ReachesIn.single
      have : Tape.mk'
          (ListBlank.mk (List.replicate (m + 1) (some false) ++ List.replicate (m + 1) (some true)))
          (ListBlank.mk []) =
          Tape.mk'
          (ListBlank.append (List.replicate (m + 1) (some false))
            (ListBlank.mk (List.replicate (m + 1) (some true))))
          (ListBlank.mk (List.replicate 0 (some true))) := by
        simp [ListBlank.append_mk]
      rw [← this]
      exact step_move (by simp [machA, Tape.mk'])
    have hend2 := dblFixF_loop M (m + 1) (ListBlank.mk (List.replicate (m + 1) (some true))) 0
    simp only [Nat.zero_add] at hend2
    have hfix_end : (Tape.mk' (ListBlank.mk (List.replicate (m + 1) (some true)))
          (ListBlank.mk (List.replicate (m + 1) (some true)))).move .left =
        Tape.mk' (ListBlank.mk (List.replicate m (some true)))
          (ListBlank.mk (some true :: List.replicate (m + 1) (some true))) := by
      simp [List.replicate_succ, Tape.move_left_mk']
    have hend3 : ReachesIn (machA M) 1
        ⟨.dblFixF, (Tape.mk' (ListBlank.mk (List.replicate (m + 1) (some true)))
          (ListBlank.mk (List.replicate (m + 1) (some true)))).move .left⟩
        ⟨.dblRewind, (Tape.mk' (ListBlank.append (List.replicate m (some true)) (ListBlank.mk []))
          (ListBlank.mk (some true :: List.replicate (m + 1) (some true)))).move .left⟩ := by
      apply ReachesIn.single
      rw [hfix_end]
      have : ListBlank.append (List.replicate m (some true)) (ListBlank.mk []) =
          ListBlank.mk (List.replicate m (some true)) := by simp
      rw [this]
      exact step_move (by simp [machA, Tape.mk'])
    have hend4 := reaches_scanLeft (machA M) .dblRewind
      (List.replicate m (some true)) (ListBlank.mk [])
      (ListBlank.mk (some true :: List.replicate (m + 1) (some true)))
      (by intro x hx; rw [List.mem_replicate] at hx; rw [hx.2]; rfl)
    simp only [List.reverse_replicate, ListBlank.append_mk, List.append_nil, List.length_replicate] at hend4
    have hrew_end : (Tape.mk' (ListBlank.mk [])
          (ListBlank.mk (List.replicate m (some true) ++ (some true :: List.replicate (m + 1) (some true))))).move .left =
        Tape.mk' (ListBlank.mk []) (ListBlank.mk (none :: List.replicate (2 * (m + 1)) (some true))) := by
      have happ : List.replicate m (some true) ++ (some true :: List.replicate (m + 1) (some true)) =
          List.replicate (2 * (m + 1)) (some true) := by
        have h1 : List.replicate m (some true) ++ (some true :: List.replicate (m + 1) (some true)) =
            (List.replicate m (some true) ++ [some true]) ++ List.replicate (m + 1) (some true) := by
          simp [List.append_assoc]
        rw [h1, ← List.replicate_succ', ← List.replicate_add]
        congr 1
        omega
      rw [happ, Tape.move_left_mk']
      rfl
    rw [hrew_end] at hend4
    have hend3' : ReachesIn (machA M) 1
        ⟨.dblFixF, (Tape.mk' (ListBlank.mk (List.replicate (m + 1) (some true)))
          (ListBlank.mk (List.replicate (m + 1) (some true)))).move .left⟩
        ⟨.dblRewind, (Tape.mk' (ListBlank.mk (List.replicate m (some true)))
          (ListBlank.mk (some true :: List.replicate (m + 1) (some true)))).move .left⟩ := by
      simpa [ListBlank.append_mk] using hend3
    have hend5 : ReachesIn (machA M) 1
        ⟨.dblRewind, Tape.mk' (ListBlank.mk []) (ListBlank.mk (none :: List.replicate (2 * (m + 1)) (some true)))⟩
        ⟨.sim 0, encTape (Tape.mk₂ [] (initVirtual (m + 1)))⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk' (ListBlank.mk [])
            (ListBlank.mk (none :: List.replicate (2 * (m + 1)) (some true)))).move .right =
          encTape (Tape.mk₂ [] (initVirtual (m + 1))) := by
        simp [encTape_mk₂, initVirtual, encList_replicate_true, encListRev_nil,
          Tape.move_right_mk']
      rw [← hm]
      exact step_move (by simp [machA, Tape.mk'])
    have htot := (((((((((hstart1.trans hstart2).trans hstart3).trans hstart4).trans hstart5).trans
      hloop).trans hend1).trans hend2).trans hend3').trans hend4).trans hend5
    refine ⟨_, ?_, htot⟩
    nlinarith

/-! #### Stage A, Phase 2: Simulating M on track 1 while maintaining track 2 invariant -/

private def track1 (T : Tape (Sym × Sym)) : Tape Sym :=
  T.map ⟨Prod.fst, rfl⟩

private theorem track1_move (T : Tape (Sym × Sym)) (d : Dir) :
    track1 (T.move d) = (track1 T).move d :=
  Tape.map_move _ _ _

private theorem track1_write_snd (T : Tape (Sym × Sym)) (b' : Sym) :
    track1 (T.write (T.head.1, b')) = track1 T := by
  simp only [track1, Tape.map_write]
  exact Tape.write_self (track1 T)

private def TrackInv (n steps : ℕ) (T : Tape (Sym × Sym)) : Prop :=
  ∃ ll rr : List (Sym × Sym),
    T = Tape.mk₂ ll rr ∧
    rr ≠ [] ∧
    (∀ p ∈ ll, p.2 ≠ none) ∧
    (∀ p ∈ rr, p.2 ≠ none) ∧
    (ll.reverse ++ rr).countP (fun p => p.2 == some true) = n ∧
    ll.length + rr.length ≤ n + 1 + steps

private theorem trackInv_init (n : ℕ) :
    TrackInv n 0 (Tape.mk₂ [] (initVirtual n)) ∧
    track1 (Tape.mk₂ [] (initVirtual n)) = Tape.mk₁ ((List.replicate n true).map some) := by
  cases n with
  | zero =>
    constructor
    · refine ⟨[], [(none, some false)], rfl, by simp, by simp, ?_, ?_, by simp⟩
      · intro p hp; simp at hp; subst hp; simp
      · simp
    · simp [track1, initVirtual, Tape.mk₁, Tape.mk₂, Tape.map_mk']
  | succ m =>
    constructor
    · refine ⟨[], List.replicate (m + 1) (some true, some true), rfl, by simp, by simp, ?_, ?_, ?_⟩
      · intro p hp; rw [List.mem_replicate] at hp; rw [hp.2]; simp
      · simp [List.countP_replicate]
      · simp
    · simp [track1, initVirtual, Tape.map_mk₂, Tape.mk₁, List.map_replicate]

private theorem sim_step {s : ℕ} (M : Machine s) (n steps : ℕ)
    (c₁ c₂ : TM0.Cfg Sym (Fin (s + 1))) (T₁ : Tape (Sym × Sym))
    (hstep : TM0.step M c₁ = some c₂)
    (ht1 : track1 T₁ = c₁.Tape)
    (hinv : TrackInv n steps T₁) :
    ∃ T₂ : Tape (Sym × Sym), ∃ dt ≤ 5,
      ReachesIn (machA M) dt ⟨.sim c₁.q, encTape T₁⟩ ⟨.sim c₂.q, encTape T₂⟩ ∧
      track1 T₂ = c₂.Tape ∧
      TrackInv n (steps + 1) T₂ := by
  simp only [TM0.step, Option.map_eq_some_iff] at hstep
  rcases hstep with ⟨⟨q', act⟩, hm, rfl⟩
  have hhead : T₁.head.1 = c₁.Tape.head := by
    have := congrArg Tape.head ht1
    simpa [track1, Tape.map] using this
  rw [← hhead] at hm
  rcases hinv with ⟨ll, rr, rfl, hrr_ne, hll2, hrr2, hcnt, hlen⟩
  rcases List.exists_cons_of_ne_nil hrr_ne with ⟨⟨a0, b0⟩, rr', rfl⟩
  have hma : M c₁.q a0 = some (q', act) := by simpa [Tape.mk₂] using hm
  have hb0 : b0 ≠ none := hrr2 (a0, b0) List.mem_cons_self
  cases act with
  | write a' =>
    let T₂ : Tape (Sym × Sym) := (Tape.mk₂ ll ((a0, b0) :: rr')).write (a', b0)
    refine ⟨T₂, 1, by omega, ?_, ?_, ?_⟩
    · apply ReachesIn.single
      have hhd : (encTape (Tape.mk₂ ll ((a0, b0) :: rr'))).head = a0 := by
        rw [encTape_head]; rfl
      have hst : machA M (.sim c₁.q) (encTape (Tape.mk₂ ll ((a0, b0) :: rr'))).head =
          some (.sim q', .write a') := by
        rw [hhd]
        simp [machA, hma]
      rw [step_write hst, encTape_write_fst]
      rfl
    · simp only [T₂, track1, Tape.map_write]
      rw [← ht1]
      rfl
    · refine ⟨ll, (a', b0) :: rr', ?_, by simp, hll2, ?_, ?_, by simp only [List.length_cons] at hlen ⊢; omega⟩
      · simp [T₂, Tape.mk₂, Tape.write_mk']
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hb0
        · exact hrr2 p (List.mem_cons_of_mem _ hp)
      · simpa [List.countP_append, List.countP_cons] using hcnt
  | move d =>
    cases d with
    | right =>
      have hhd : (encTape (Tape.mk₂ ll ((a0, b0) :: rr'))).head = a0 := by
        rw [encTape_head]; rfl
      have hst1 : ReachesIn (machA M) 1
          ⟨.sim c₁.q, encTape (Tape.mk₂ ll ((a0, b0) :: rr'))⟩
          ⟨.simR1 q', (encTape (Tape.mk₂ ll ((a0, b0) :: rr'))).move .right⟩ := by
        apply ReachesIn.single
        exact step_move (by rw [hhd]; simp [machA, hma])
      have hst2 : ReachesIn (machA M) 1
          ⟨.simR1 q', (encTape (Tape.mk₂ ll ((a0, b0) :: rr'))).move .right⟩
          ⟨.simR2 q', encTape ((Tape.mk₂ ll ((a0, b0) :: rr')).move .right)⟩ := by
        apply ReachesIn.single
        rw [← encTape_move_right_twice]
        exact step_move (by simp [machA])
      have hst3 : ReachesIn (machA M) 1
          ⟨.simR2 q', encTape ((Tape.mk₂ ll ((a0, b0) :: rr')).move .right)⟩
          ⟨.simMark q', (encTape ((Tape.mk₂ ll ((a0, b0) :: rr')).move .right)).move .right⟩ := by
        apply ReachesIn.single
        exact step_move (by simp [machA])
      cases rr' with
      | nil =>
        let T_mv := (Tape.mk₂ ll [(a0, b0)]).move .right
        let T₂ := T_mv.write (T_mv.head.1, some false)
        have hmv_eq : T_mv = Tape.mk₂ ((a0, b0) :: ll) [] := by
          simp [T_mv, Tape.mk₂, Tape.move_right_mk']
        have hmv_hd2 : ((encTape T_mv).move .right).head = none := by
          rw [encTape_move_right_once, Tape.mk'_head, ListBlank.head_cons, hmv_eq]
          rfl
        have hst4 : ReachesIn (machA M) 1
            ⟨.simMark q', (encTape T_mv).move .right⟩
            ⟨.simBack q', ((encTape T_mv).move .right).write (some false)⟩ := by
          apply ReachesIn.single
          exact step_write (by rw [hmv_hd2]; simp [machA])
        have hst5 : ReachesIn (machA M) 1
            ⟨.simBack q', ((encTape T_mv).move .right).write (some false)⟩
            ⟨.sim q', encTape T₂⟩ := by
          apply ReachesIn.single
          rw [← encTape_write_snd_after_right]
          exact step_move (by simp [machA])
        refine ⟨T₂, 5, by omega, (((hst1.trans hst2).trans hst3).trans hst4).trans hst5, ?_, ?_⟩
        · dsimp only [T₂, T_mv]
          rw [track1_write_snd, track1_move, ht1]
        · refine ⟨(a0, b0) :: ll, [(none, some false)], ?_, by simp, ?_, ?_, ?_, ?_⟩
          · simp [T₂, hmv_eq, Tape.mk₂, Tape.write_mk']
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact hb0
            · exact hll2 p hp
          · intro p hp; simp at hp; subst hp; simp
          · simpa [List.countP_append, List.countP_cons] using hcnt
          · simp only [List.length_cons, List.length_nil] at hlen ⊢
            omega
      | cons p1 rr'' =>
        let T₂ := (Tape.mk₂ ll ((a0, b0) :: p1 :: rr'')).move .right
        have hT2_eq : T₂ = Tape.mk₂ ((a0, b0) :: ll) (p1 :: rr'') := by
          simp [T₂, Tape.mk₂, Tape.move_right_mk']
        have hp1_ne : p1.2 ≠ none := hrr2 p1 (List.mem_cons_of_mem _ List.mem_cons_self)
        rcases Option.ne_none_iff_exists'.mp hp1_ne with ⟨b1, hb1⟩
        have hmv_hd2 : ((encTape T₂).move .right).head = some b1 := by
          rw [encTape_move_right_once, Tape.mk'_head, ListBlank.head_cons, hT2_eq]
          simpa [Tape.mk₂] using hb1
        have hst4 : ReachesIn (machA M) 1
            ⟨.simMark q', (encTape T₂).move .right⟩
            ⟨.sim q', encTape T₂⟩ := by
          apply ReachesIn.single
          rw [step_move (q' := .sim q') (d := .left) (by rw [hmv_hd2]; simp [machA]),
            Tape.move_right_left]
        refine ⟨T₂, 4, by omega, ((hst1.trans hst2).trans hst3).trans hst4, ?_, ?_⟩
        · dsimp only [T₂]
          rw [track1_move, ht1]
        · refine ⟨(a0, b0) :: ll, p1 :: rr'', hT2_eq, by simp, ?_, ?_, ?_, ?_⟩
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact hb0
            · exact hll2 p hp
          · intro p hp
            exact hrr2 p (List.mem_cons_of_mem _ hp)
          · simpa [List.reverse_cons, List.append_assoc] using hcnt
          · simp only [List.length_cons] at hlen ⊢
            omega
    | left =>
      have hhd : (encTape (Tape.mk₂ ll ((a0, b0) :: rr'))).head = a0 := by
        rw [encTape_head]; rfl
      have hst1 : ReachesIn (machA M) 1
          ⟨.sim c₁.q, encTape (Tape.mk₂ ll ((a0, b0) :: rr'))⟩
          ⟨.simMark q', (encTape (Tape.mk₂ ll ((a0, b0) :: rr'))).move .left⟩ := by
        apply ReachesIn.single
        exact step_move (by rw [hhd]; simp [machA, hma])
      cases ll with
      | nil =>
        let T_mv := (Tape.mk₂ [] ((a0, b0) :: rr')).move .left
        let T₂ := T_mv.write (T_mv.head.1, some false)
        have hmv_eq : T_mv = Tape.mk₂ [] ((none, none) :: (a0, b0) :: rr') := by
          simp [T_mv, Tape.mk₂, Tape.move_left_mk']
        have hmv_hd2 : ((encTape (Tape.mk₂ [] ((a0, b0) :: rr'))).move .left).head = none := by
          rw [encTape_move_left_once, Tape.mk'_head, ListBlank.head_cons]
          rfl
        have hst2 : ReachesIn (machA M) 1
            ⟨.simMark q', (encTape (Tape.mk₂ [] ((a0, b0) :: rr'))).move .left⟩
            ⟨.simBack q', ((encTape (Tape.mk₂ [] ((a0, b0) :: rr'))).move .left).write (some false)⟩ := by
          apply ReachesIn.single
          exact step_write (by rw [hmv_hd2]; simp [machA])
        have hst3 : ReachesIn (machA M) 1
            ⟨.simBack q', ((encTape (Tape.mk₂ [] ((a0, b0) :: rr'))).move .left).write (some false)⟩
            ⟨.sim q', encTape T₂⟩ := by
          apply ReachesIn.single
          rw [← encTape_write_snd_after_left]
          exact step_move (by simp [machA])
        refine ⟨T₂, 3, by omega, (hst1.trans hst2).trans hst3, ?_, ?_⟩
        · dsimp only [T₂, T_mv]
          rw [track1_write_snd, track1_move, ht1]
        · refine ⟨[], (none, some false) :: (a0, b0) :: rr', ?_, by simp, by simp, ?_, ?_, ?_⟩
          · simp [T₂, hmv_eq, Tape.mk₂, Tape.write_mk']
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · simp
            · exact hrr2 p hp
          · simpa [List.countP_cons] using hcnt
          · simp only [List.length_nil, List.length_cons] at hlen ⊢
            omega
      | cons p1 ll' =>
        let T₂ := (Tape.mk₂ (p1 :: ll') ((a0, b0) :: rr')).move .left
        have hT2_eq : T₂ = Tape.mk₂ ll' (p1 :: (a0, b0) :: rr') := by
          simp [T₂, Tape.mk₂, Tape.move_left_mk']
        have hp1_ne : p1.2 ≠ none := hll2 p1 List.mem_cons_self
        rcases Option.ne_none_iff_exists'.mp hp1_ne with ⟨b1, hb1⟩
        have hmv_hd2 : ((encTape (Tape.mk₂ (p1 :: ll') ((a0, b0) :: rr'))).move .left).head = some b1 := by
          rw [encTape_move_left_once, Tape.mk'_head, ListBlank.head_cons]
          simpa [Tape.mk₂] using hb1
        have hst2 : ReachesIn (machA M) 1
            ⟨.simMark q', (encTape (Tape.mk₂ (p1 :: ll') ((a0, b0) :: rr'))).move .left⟩
            ⟨.sim q', encTape T₂⟩ := by
          apply ReachesIn.single
          rw [← encTape_move_left_twice]
          exact step_move (by rw [hmv_hd2]; simp [machA])
        refine ⟨T₂, 2, by omega, hst1.trans hst2, ?_, ?_⟩
        · dsimp only [T₂]
          rw [track1_move, ht1]
        · refine ⟨ll', p1 :: (a0, b0) :: rr', hT2_eq, by simp, ?_, ?_, ?_, ?_⟩
          · intro p hp; exact hll2 p (List.mem_cons_of_mem _ hp)
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hp1_ne
            · exact hrr2 p hp
          · simpa [List.reverse_cons, List.append_assoc] using hcnt
          · simp only [List.length_cons] at hlen ⊢
            omega

private theorem sim_iter {s : ℕ} (M : Machine s) (n : ℕ) :
    ∀ (steps : ℕ) (c₁ c₂ : TM0.Cfg Sym (Fin (s + 1))) (T₁ : Tape (Sym × Sym)) (base : ℕ),
      ReachesIn M steps c₁ c₂ →
      track1 T₁ = c₁.Tape →
      TrackInv n base T₁ →
      ∃ T₂ : Tape (Sym × Sym), ∃ dt ≤ 5 * steps,
        ReachesIn (machA M) dt ⟨.sim c₁.q, encTape T₁⟩ ⟨.sim c₂.q, encTape T₂⟩ ∧
        track1 T₂ = c₂.Tape ∧
        TrackInv n (base + steps) T₂
  | 0, c₁, c₂, T₁, base, hr, ht1, hinv => by
    simp only [ReachesIn, Function.iterate_zero_apply, Option.some.injEq] at hr
    subst hr
    exact ⟨T₁, 0, by omega, ReachesIn.refl _ _, ht1, by simpa using hinv⟩
  | steps + 1, c₁, c₂, T₁, base, hr, ht1, hinv => by
    unfold ReachesIn at hr
    rw [Function.iterate_succ_apply] at hr
    cases hs : TM0.step M c₁ with
    | none =>
      simp only [Option.bind_some, hs] at hr
      have hnone : ∀ m, (fun v : Option (TM0.Cfg Sym (Fin (s + 1))) => v.bind (TM0.step M))^[m] none = none := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
      rw [hnone] at hr
      cases hr
    | some mid =>
      simp only [Option.bind_some, hs] at hr
      rcases sim_step M n base c₁ mid T₁ hs ht1 hinv with ⟨Tmid, dt1, hdt1, hreach1, htmid, hinvmid⟩
      rcases sim_iter M n steps mid c₂ Tmid (base + 1) hr htmid hinvmid with ⟨T₂, dt2, hdt2, hreach2, ht2, hinv2⟩
      refine ⟨T₂, dt1 + dt2, by omega, hreach1.trans hreach2, ht2, ?_⟩
      have hadd : base + 1 + steps = base + (steps + 1) := by omega
      rwa [hadd] at hinv2

/-! #### Stage A, Phase 3: Clear left track 1, extract field n, extract out -/

private theorem pairScanRight {Q : Type} [Inhabited Q]
    (M : TM0.Machine Sym Q) (q1 q2 : Q)
    (pairs : List (Sym × Sym)) (L R : ListBlank Sym)
    (h1 : ∀ p ∈ pairs, M q1 p.1 = some (q2, .move .right))
    (h2 : ∀ p ∈ pairs, M q2 p.2 = some (q1, .move .right)) :
    ReachesIn M (2 * pairs.length)
      ⟨q1, Tape.mk' L (ListBlank.append (encList pairs) R)⟩
      ⟨q1, Tape.mk' (ListBlank.append (encListRev pairs.reverse) L) R⟩ := by
  induction pairs generalizing L with
  | nil =>
    simpa [encList_nil, encListRev_nil, ListBlank.append] using ReachesIn.refl M _
  | cons p ps ih =>
    have hs1 : ReachesIn M 1
        ⟨q1, Tape.mk' L (ListBlank.append (p.1 :: p.2 :: encList ps) R)⟩
        ⟨q2, Tape.mk' (L.cons p.1) (ListBlank.append (p.2 :: encList ps) R)⟩ := by
      apply ReachesIn.single
      rw [← tape_mk'_append_move_right]
      exact step_move (by rw [tape_mk'_append_head]; exact h1 p List.mem_cons_self)
    have hs2 : ReachesIn M 1
        ⟨q2, Tape.mk' (L.cons p.1) (ListBlank.append (p.2 :: encList ps) R)⟩
        ⟨q1, Tape.mk' ((L.cons p.1).cons p.2) (ListBlank.append (encList ps) R)⟩ := by
      apply ReachesIn.single
      rw [← tape_mk'_append_move_right (L.cons p.1) R p.2 (encList ps)]
      exact step_move (by rw [tape_mk'_append_head]; exact h2 p List.mem_cons_self)
    have hrest := ih ((L.cons p.1).cons p.2)
      (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
    have htot := (hs1.trans hs2).trans hrest
    have hlen : 1 + 1 + 2 * ps.length = 2 * (p :: ps).length := by simp; omega
    rw [hlen] at htot
    have hl : ListBlank.append (encListRev ps.reverse) ((L.cons p.1).cons p.2) =
        ListBlank.append (encListRev (p :: ps).reverse) L := by
      rw [List.reverse_cons, encListRev_append, ListBlank.append_assoc]
      rfl
    rw [hl] at htot
    exact htot

private theorem pairScanLeft {Q : Type} [Inhabited Q]
    (M : TM0.Machine Sym Q) (q1 q2 : Q)
    (pairs : List (Sym × Sym)) (L R : ListBlank Sym)
    (h1 : ∀ a, M q1 a = some (q2, .move .left))
    (h2 : ∀ p ∈ pairs, M q2 p.2 = some (q1, .move .left)) :
    ReachesIn M (2 * pairs.length)
      ⟨q1, Tape.mk' (ListBlank.append (encListRev pairs.reverse) L) R⟩
      ⟨q1, Tape.mk' L (ListBlank.append (encList pairs) R)⟩ := by
  induction pairs using List.reverseRecOn generalizing R with
  | nil =>
    simpa [encList_nil, encListRev_nil, ListBlank.append] using ReachesIn.refl M _
  | append_singleton ps p ih =>
    have hrev : (ps ++ [p]).reverse = p :: ps.reverse := by simp
    rw [hrev, encListRev_cons]
    have hs1 : ReachesIn M 1
        ⟨q1, Tape.mk' (ListBlank.append (p.2 :: p.1 :: encListRev ps.reverse) L) R⟩
        ⟨q2, Tape.mk' (ListBlank.append (p.1 :: encListRev ps.reverse) L) (R.cons p.2)⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk' (ListBlank.append (p.2 :: p.1 :: encListRev ps.reverse) L) R).move .left =
          Tape.mk' (ListBlank.append (p.1 :: encListRev ps.reverse) L) (R.cons p.2) := by
        simp [ListBlank.append, Tape.move_left_mk']
      rw [← hm]
      exact step_move (h1 _)
    have hs2 : ReachesIn M 1
        ⟨q2, Tape.mk' (ListBlank.append (p.1 :: encListRev ps.reverse) L) (R.cons p.2)⟩
        ⟨q1, Tape.mk' (ListBlank.append (encListRev ps.reverse) L) ((R.cons p.2).cons p.1)⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk' (ListBlank.append (p.1 :: encListRev ps.reverse) L) (R.cons p.2)).move .left =
          Tape.mk' (ListBlank.append (encListRev ps.reverse) L) ((R.cons p.2).cons p.1) := by
        simp [ListBlank.append, Tape.move_left_mk']
      rw [← hm]
      exact step_move (by simpa [Tape.mk'] using h2 p (by simp))
    have hrest := ih ((R.cons p.2).cons p.1) (fun x hx => h2 x (by simp [hx]))
    have htot := (hs1.trans hs2).trans hrest
    have hlen : 1 + 1 + 2 * ps.length = 2 * (ps ++ [p]).length := by simp; omega
    have hr : ListBlank.append (encList ps) ((R.cons p.2).cons p.1) =
        ListBlank.append (encList (ps ++ [p])) R := by
      rw [encList_append, ListBlank.append_assoc]
      rfl
    rw [hlen, hr] at htot
    exact htot

private theorem clearLeft_loop {s : ℕ} (M : Machine s) (ll : List (Sym × Sym)) :
    ∀ (rr : List (Sym × Sym)),
      (∀ p ∈ ll, p.2 ≠ none) →
      ReachesIn (machA M) (3 * ll.length + 1)
        ⟨.clearLRead2, (Tape.mk' (ListBlank.mk (encListRev ll)) (ListBlank.mk (encList rr))).move .left⟩
        ⟨.nScan1, Tape.mk' (ListBlank.mk [])
          (ListBlank.mk (encList (ll.reverse.map (fun p => (none, p.2)) ++ rr)))⟩ := by
  induction ll with
  | nil =>
    intro rr _
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil, List.map_nil,
      List.nil_append, encListRev_nil]
    apply ReachesIn.single
    have hm1 : (Tape.mk' (ListBlank.mk []) (ListBlank.mk (encList rr))).move .left =
        Tape.mk' (ListBlank.mk []) (ListBlank.mk (none :: encList rr)) := by
      simp [Tape.move_left_mk']
    rw [hm1]
    have hm2 : (Tape.mk' (ListBlank.mk []) (ListBlank.mk (none :: encList rr))).move .right =
        Tape.mk' (ListBlank.mk []) (ListBlank.mk (encList rr)) := by
      simp [Tape.move_right_mk']
    rw [← hm2]
    exact step_move (by simp [machA, Tape.mk'])
  | cons p ll' ih =>
    intro rr hll
    have hp2 : p.2 ≠ none := hll p List.mem_cons_self
    rcases Option.ne_none_iff_exists'.mp hp2 with ⟨b, hb⟩
    have hm_start : (Tape.mk' (ListBlank.mk (encListRev (p :: ll'))) (ListBlank.mk (encList rr))).move .left =
        Tape.mk' (ListBlank.mk (p.1 :: encListRev ll')) (ListBlank.mk (p.2 :: encList rr)) := by
      simp [encListRev_cons, Tape.move_left_mk']
    have h1 : ReachesIn (machA M) 1
        ⟨.clearLRead2, (Tape.mk' (ListBlank.mk (encListRev (p :: ll'))) (ListBlank.mk (encList rr))).move .left⟩
        ⟨.clearLErase, Tape.mk' (ListBlank.mk (encListRev ll')) (ListBlank.mk (p.1 :: p.2 :: encList rr))⟩ := by
      apply ReachesIn.single
      rw [hm_start]
      have hm2 : (Tape.mk' (ListBlank.mk (p.1 :: encListRev ll')) (ListBlank.mk (p.2 :: encList rr))).move .left =
          Tape.mk' (ListBlank.mk (encListRev ll')) (ListBlank.mk (p.1 :: p.2 :: encList rr)) := by
        simp [Tape.move_left_mk']
      rw [← hm2]
      exact step_move (by simp [machA, Tape.mk', hb])
    have h2 : ReachesIn (machA M) 1
        ⟨.clearLErase, Tape.mk' (ListBlank.mk (encListRev ll')) (ListBlank.mk (p.1 :: p.2 :: encList rr))⟩
        ⟨.clearLCheck, Tape.mk' (ListBlank.mk (encListRev ll')) (ListBlank.mk (encList ((none, p.2) :: rr)))⟩ := by
      apply ReachesIn.single
      have hw : (Tape.mk' (ListBlank.mk (encListRev ll')) (ListBlank.mk (p.1 :: p.2 :: encList rr))).write none =
          Tape.mk' (ListBlank.mk (encListRev ll')) (ListBlank.mk (encList ((none, p.2) :: rr))) := by
        simp [encList_cons, Tape.write_mk']
      rw [← hw]
      exact step_write (by simp [machA])
    have h3 : ReachesIn (machA M) 1
        ⟨.clearLCheck, Tape.mk' (ListBlank.mk (encListRev ll')) (ListBlank.mk (encList ((none, p.2) :: rr)))⟩
        ⟨.clearLRead2, (Tape.mk' (ListBlank.mk (encListRev ll')) (ListBlank.mk (encList ((none, p.2) :: rr)))).move .left⟩ := by
      apply ReachesIn.single
      exact step_move (by simp [machA])
    have h4 := ih ((none, p.2) :: rr) (fun x hx => hll x (List.mem_cons_of_mem _ hx))
    have htot := ((h1.trans h2).trans h3).trans h4
    have hlen : 1 + 1 + 1 + (3 * ll'.length + 1) = 3 * (p :: ll').length + 1 := by simp; omega
    have hl : ll'.reverse.map (fun p => (none, p.2)) ++ ((none, p.2) :: rr) =
        (p :: ll').reverse.map (fun p => (none, p.2)) ++ rr := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hlen, hl] at htot
    exact htot

private theorem emitAndReturn {s : ℕ} (M : Machine s)
    (b inN : Bool) (S : List (Sym × Sym)) (out0 : Word)
    (hS : ∀ p ∈ S, p.2 ≠ none) :
    ReachesIn (machA M) (2 * out0.length + 2 * S.length + 5)
      ⟨.emitOut b inN, Tape.mk'
        (ListBlank.mk (none :: none :: encListRev S.reverse))
        (ListBlank.mk (out0.map some))⟩
      ⟨if inN then .nScan1 else .outScan1, Tape.mk'
        (ListBlank.mk [])
        (ListBlank.mk (encList S ++ [none, none] ++ (out0 ++ [b]).map some))⟩ := by
  have h1 := reaches_scanRight (machA M) (.emitOut b inN)
    (out0.map some) (ListBlank.mk (none :: none :: encListRev S.reverse)) (ListBlank.mk [])
    (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
      rfl)
  simp only [ListBlank.append_mk, List.append_nil, List.length_map] at h1
  have h2 : ReachesIn (machA M) 1
      ⟨.emitOut b inN, Tape.mk'
        (ListBlank.mk ((out0.map some).reverse ++ (none :: none :: encListRev S.reverse)))
        (ListBlank.mk [])⟩
      ⟨.retOut inN, (Tape.mk'
        (ListBlank.append (some b :: (out0.map some).reverse)
          (ListBlank.mk (none :: none :: encListRev S.reverse)))
        (ListBlank.mk [])).move .left⟩ := by
    apply ReachesIn.single
    have hw : (Tape.mk'
        (ListBlank.mk ((out0.map some).reverse ++ (none :: none :: encListRev S.reverse)))
        (ListBlank.mk [])).write (some b) =
        (Tape.mk'
          (ListBlank.append (some b :: (out0.map some).reverse)
            (ListBlank.mk (none :: none :: encListRev S.reverse)))
          (ListBlank.mk [])).move .left := by
      simp [Tape.write_mk', ListBlank.append_mk, Tape.move_left_mk']
    rw [← hw]
    exact step_write (by simp [machA, Tape.mk'])
  simp only [ListBlank.append_mk] at h2
  have h3 := reaches_scanLeft (machA M) (.retOut inN)
    (some b :: (out0.map some).reverse)
    (ListBlank.mk (none :: none :: encListRev S.reverse)) (ListBlank.mk [])
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_reverse, List.mem_map] at hx
      rcases hx with rfl | ⟨c, _, rfl⟩ <;> rfl)
  have hrev_out : (some b :: (out0.map some).reverse).reverse = (out0 ++ [b]).map some := by
    simp [List.map_append]
  rw [hrev_out] at h3
  simp only [ListBlank.append_mk, List.append_nil, List.length_cons, List.length_reverse,
    List.length_map] at h3
  have h3_end : (Tape.mk' (ListBlank.mk (none :: none :: encListRev S.reverse))
        (ListBlank.mk ((out0 ++ [b]).map some))).move .left =
      Tape.mk' (ListBlank.mk (none :: encListRev S.reverse))
        (ListBlank.mk (none :: (out0 ++ [b]).map some)) := by
    simp [Tape.move_left_mk']
  rw [h3_end] at h3
  have h4 : ReachesIn (machA M) 1
      ⟨.retOut inN, Tape.mk' (ListBlank.mk (none :: encListRev S.reverse))
        (ListBlank.mk (none :: (out0 ++ [b]).map some))⟩
      ⟨.retS1 inN, Tape.mk' (ListBlank.append (encListRev S.reverse) (ListBlank.mk []))
        (ListBlank.mk (none :: none :: (out0 ++ [b]).map some))⟩ := by
    apply ReachesIn.single
    have hm : (Tape.mk' (ListBlank.mk (none :: encListRev S.reverse))
          (ListBlank.mk (none :: (out0 ++ [b]).map some))).move .left =
        Tape.mk' (ListBlank.append (encListRev S.reverse) (ListBlank.mk []))
          (ListBlank.mk (none :: none :: (out0 ++ [b]).map some)) := by
      simp [Tape.move_left_mk', ListBlank.append_mk]
    rw [← hm]
    exact step_move (by simp [machA, Tape.mk'])
  have h5 := pairScanLeft (machA M) (.retS1 inN) (.retS2 inN) S
    (ListBlank.mk []) (ListBlank.mk (none :: none :: (out0 ++ [b]).map some))
    (fun a => rfl)
    (fun p hp => by
      rcases Option.ne_none_iff_exists'.mp (hS p hp) with ⟨c, hc⟩
      rw [hc]; rfl)
  simp only [ListBlank.append_mk, List.append_nil] at h5
  have h4' : ReachesIn (machA M) 1
      ⟨.retOut inN, Tape.mk' (ListBlank.mk (none :: encListRev S.reverse))
        (ListBlank.mk (none :: (out0 ++ [b]).map some))⟩
      ⟨.retS1 inN, Tape.mk' (ListBlank.mk (encListRev S.reverse))
        (ListBlank.mk (none :: none :: (out0 ++ [b]).map some))⟩ := by
    simpa [ListBlank.append_mk] using h4
  have h6 : ReachesIn (machA M) 1
      ⟨.retS1 inN, Tape.mk' (ListBlank.mk [])
        (ListBlank.mk (encList S ++ (none :: none :: (out0 ++ [b]).map some)))⟩
      ⟨.retS2 inN, Tape.mk' (ListBlank.mk [])
        (ListBlank.mk (none :: (encList S ++ (none :: none :: (out0 ++ [b]).map some))))⟩ := by
    apply ReachesIn.single
    have hm : (Tape.mk' (ListBlank.mk [])
          (ListBlank.mk (encList S ++ (none :: none :: (out0 ++ [b]).map some)))).move .left =
        Tape.mk' (ListBlank.mk [])
          (ListBlank.mk (none :: (encList S ++ (none :: none :: (out0 ++ [b]).map some)))) := by
      simp [Tape.move_left_mk']
    rw [← hm]
    exact step_move (by simp [machA])
  have h7 : ReachesIn (machA M) 1
      ⟨.retS2 inN, Tape.mk' (ListBlank.mk [])
        (ListBlank.mk (none :: (encList S ++ (none :: none :: (out0 ++ [b]).map some))))⟩
      ⟨if inN then .nScan1 else .outScan1, Tape.mk' (ListBlank.mk [])
        (ListBlank.mk (encList S ++ [none, none] ++ (out0 ++ [b]).map some))⟩ := by
    apply ReachesIn.single
    have hm : (Tape.mk' (ListBlank.mk [])
          (ListBlank.mk (none :: (encList S ++ (none :: none :: (out0 ++ [b]).map some))))).move .right =
        Tape.mk' (ListBlank.mk [])
          (ListBlank.mk (encList S ++ [none, none] ++ (out0 ++ [b]).map some)) := by
      simp [Tape.move_right_mk', List.append_assoc]
    rw [← hm]
    exact step_move (by simp [machA, Tape.mk'])
  have htot := (((((h1.trans h2).trans h3).trans h4').trans h5).trans h6).trans h7
  have hlen : out0.length + 1 + (out0.length + 1) + 1 + 2 * S.length + 1 + 1 =
      2 * out0.length + 2 * S.length + 5 := by omega
  rwa [hlen] at htot

private theorem goSepAndEmit {s : ℕ} (M : Machine s)
    (b inN : Bool) (S₁ S₂ : List (Sym × Sym)) (out0 : Word)
    (hS₁ : ∀ p ∈ S₁, p.2 ≠ none) (hS₂ : ∀ p ∈ S₂, p.2 ≠ none) :
    ReachesIn (machA M) (2 * S₂.length + 2 + (2 * out0.length + 2 * (S₁ ++ S₂).length + 5))
      ⟨.goSep1 b inN, Tape.mk'
        (ListBlank.mk (encListRev S₁.reverse))
        (ListBlank.mk (encList S₂ ++ [none, none] ++ out0.map some))⟩
      ⟨if inN then .nScan1 else .outScan1, Tape.mk'
        (ListBlank.mk [])
        (ListBlank.mk (encList (S₁ ++ S₂) ++ [none, none] ++ (out0 ++ [b]).map some))⟩ := by
  have h1 := pairScanRight (machA M) (.goSep1 b inN) (.goSep2 b inN) S₂
    (ListBlank.mk (encListRev S₁.reverse))
    (ListBlank.mk (none :: none :: out0.map some))
    (fun _ _ => rfl)
    (fun p hp => by
      rcases Option.ne_none_iff_exists'.mp (hS₂ p hp) with ⟨c, hc⟩
      rw [hc]; rfl)
  simp only [ListBlank.append_mk] at h1
  have hrev_app : encListRev S₂.reverse ++ encListRev S₁.reverse = encListRev (S₁ ++ S₂).reverse := by
    rw [List.reverse_append, encListRev_append]
  rw [hrev_app] at h1
  have h2 : ReachesIn (machA M) 1
      ⟨.goSep1 b inN, Tape.mk' (ListBlank.mk (encListRev (S₁ ++ S₂).reverse))
        (ListBlank.mk (none :: none :: out0.map some))⟩
      ⟨.goSep2 b inN, Tape.mk' (ListBlank.mk (none :: encListRev (S₁ ++ S₂).reverse))
        (ListBlank.mk (none :: out0.map some))⟩ := by
    apply ReachesIn.single
    have hm : (Tape.mk' (ListBlank.mk (encListRev (S₁ ++ S₂).reverse))
          (ListBlank.mk (none :: none :: out0.map some))).move .right =
        Tape.mk' (ListBlank.mk (none :: encListRev (S₁ ++ S₂).reverse))
          (ListBlank.mk (none :: out0.map some)) := by
      simp [Tape.move_right_mk']
    rw [← hm]
    exact step_move (by simp [machA])
  have h3 : ReachesIn (machA M) 1
      ⟨.goSep2 b inN, Tape.mk' (ListBlank.mk (none :: encListRev (S₁ ++ S₂).reverse))
        (ListBlank.mk (none :: out0.map some))⟩
      ⟨.emitOut b inN, Tape.mk' (ListBlank.mk (none :: none :: encListRev (S₁ ++ S₂).reverse))
        (ListBlank.mk (out0.map some))⟩ := by
    apply ReachesIn.single
    have hm : (Tape.mk' (ListBlank.mk (none :: encListRev (S₁ ++ S₂).reverse))
          (ListBlank.mk (none :: out0.map some))).move .right =
        Tape.mk' (ListBlank.mk (none :: none :: encListRev (S₁ ++ S₂).reverse))
          (ListBlank.mk (out0.map some)) := by
      simp [Tape.move_right_mk']
    rw [← hm]
    exact step_move (by simp [machA, Tape.mk'])
  have h4 := emitAndReturn M b inN (S₁ ++ S₂) out0 (by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hS₁ p h
    · exact hS₂ p h)
  have htot := ((h1.trans h2).trans h3).trans h4
  have hlen : 2 * S₂.length + 1 + 1 + (2 * out0.length + 2 * (S₁ ++ S₂).length + 5) =
      2 * S₂.length + 2 + (2 * out0.length + 2 * (S₁ ++ S₂).length + 5) := by omega
  have hstart : encList S₂ ++ [none, none] ++ out0.map some =
      encList S₂ ++ (none :: none :: out0.map some) := by simp [List.append_assoc]
  rw [hlen, ← hstart] at htot
  exact htot

private theorem split_first_true (S : List (Sym × Sym)) (hS : ∀ p ∈ S, p.2 ≠ none)
    (hcnt : 0 < S.countP (fun p => p.2 == some true)) :
    ∃ (S₁ S₂ : List (Sym × Sym)) (a : Sym),
      S = S₁ ++ (a, some true) :: S₂ ∧ (∀ p ∈ S₁, p.2 = some false) := by
  induction S with
  | nil => simp at hcnt
  | cons p S ih =>
    rcases p with ⟨a, b⟩
    have hb : b ≠ none := hS (a, b) List.mem_cons_self
    cases b with
    | none => exact absurd rfl hb
    | some c =>
      cases c with
      | true =>
        exact ⟨[], S, a, rfl, by simp⟩
      | false =>
        have hcnt' : 0 < S.countP (fun p => p.2 == some true) := by
          simpa [List.countP_cons] using hcnt
        rcases ih (fun x hx => hS x (List.mem_cons_of_mem _ hx)) hcnt' with ⟨S₁, S₂, a', rfl, hS₁⟩
        refine ⟨(a, some false) :: S₁, S₂, a', rfl, ?_⟩
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · rfl
        · exact hS₁ q hq

private theorem stageA_copyN {s : ℕ} (M : Machine s) (k : ℕ) :
    ∀ (S : List (Sym × Sym)) (out0 : Word),
      (∀ p ∈ S, p.2 ≠ none) →
      S.countP (fun p => p.2 == some true) = k →
      ∃ t ≤ (k + 1) * (4 * S.length + 2 * (out0.length + k) + 12),
        ReachesIn (machA M) t
          ⟨.nScan1, Tape.mk' (ListBlank.mk [])
            (ListBlank.mk (encList S ++ [none, none] ++ out0.map some))⟩
          ⟨.outScan1, Tape.mk' (ListBlank.mk [])
            (ListBlank.mk (encList (S.map fun p => (p.1, some false)) ++
              [none, none] ++ (out0 ++ field k).map some))⟩ := by
  induction k with
  | zero =>
    intro S out0 hS hcnt
    have hallF : ∀ p ∈ S, p.2 = some false := by
      intro p hp
      have hne : p.2 ≠ none := hS p hp
      have hnot : (p.2 == some true) = false := by
        by_contra h
        have htrue : (p.2 == some true) = true := by cases h' : (p.2 == some true) <;> simp_all
        have hpos : 0 < S.countP (fun p => p.2 == some true) := List.countP_pos_iff.mpr ⟨p, hp, htrue⟩
        omega
      rcases Option.ne_none_iff_exists'.mp hne with ⟨c, hc⟩
      cases c with
      | false => exact hc
      | true => rw [hc] at hnot; simp at hnot
    have hmap : S.map (fun p => (p.1, some false)) = S := by
      induction S with
      | nil => rfl
      | cons p ps ihS =>
        rcases p with ⟨a, b⟩
        have hb : b = some false := hallF (a, b) List.mem_cons_self
        rw [List.map_cons, hb, ihS (fun q hq => hS q (List.mem_cons_of_mem _ hq))
          (by simpa [hb] using hcnt) (fun q hq => hallF q (List.mem_cons_of_mem _ hq))]
    have h1 := pairScanRight (machA M) .nScan1 .nScan2 S
      (ListBlank.mk []) (ListBlank.mk (none :: none :: out0.map some))
      (fun _ _ => rfl)
      (fun p hp => by rw [hallF p hp]; rfl)
    simp only [ListBlank.append_mk, List.append_nil] at h1
    have h2 : ReachesIn (machA M) 1
        ⟨.nScan1, Tape.mk' (ListBlank.mk (encListRev S.reverse))
          (ListBlank.mk (none :: none :: out0.map some))⟩
        ⟨.nScan2, Tape.mk' (ListBlank.mk (none :: encListRev S.reverse))
          (ListBlank.mk (none :: out0.map some))⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk' (ListBlank.mk (encListRev S.reverse))
            (ListBlank.mk (none :: none :: out0.map some))).move .right =
          Tape.mk' (ListBlank.mk (none :: encListRev S.reverse))
            (ListBlank.mk (none :: out0.map some)) := by
        simp [Tape.move_right_mk']
      rw [← hm]
      exact step_move (by simp [machA])
    have h3 : ReachesIn (machA M) 1
        ⟨.nScan2, Tape.mk' (ListBlank.mk (none :: encListRev S.reverse))
          (ListBlank.mk (none :: out0.map some))⟩
        ⟨.emitOut false false, Tape.mk' (ListBlank.mk (none :: none :: encListRev S.reverse))
          (ListBlank.mk (out0.map some))⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk' (ListBlank.mk (none :: encListRev S.reverse))
            (ListBlank.mk (none :: out0.map some))).move .right =
          Tape.mk' (ListBlank.mk (none :: none :: encListRev S.reverse))
            (ListBlank.mk (out0.map some)) := by
        simp [Tape.move_right_mk']
      rw [← hm]
      exact step_move (by simp [machA, Tape.mk'])
    have h4 := emitAndReturn M false false S out0 hS
    simp only [Bool.false_eq_true, ↓reduceIte] at h4
    have htot := ((h1.trans h2).trans h3).trans h4
    rw [hmap]
    have hstart : encList S ++ [none, none] ++ out0.map some =
        encList S ++ (none :: none :: out0.map some) := by simp [List.append_assoc]
    rw [hstart]
    exact ⟨_, by omega, htot⟩
  | succ k ih =>
    intro S out0 hS hcnt
    rcases split_first_true S hS (by omega) with ⟨S₁, S₂, a, rfl, hS₁⟩
    let S' := S₁ ++ [(a, some false)] ++ S₂
    have hS₁2 : ∀ p ∈ S₁, p.2 ≠ none := fun p hp => by rw [hS₁ p hp]; simp
    have hS₂2 : ∀ p ∈ S₂, p.2 ≠ none := fun p hp => hS p (by simp [hp])
    have h1 := pairScanRight (machA M) .nScan1 .nScan2 S₁
      (ListBlank.mk [])
      (ListBlank.mk (a :: some true :: encList S₂ ++ [none, none] ++ out0.map some))
      (fun _ _ => rfl)
      (fun p hp => by rw [hS₁ p hp]; rfl)
    simp only [ListBlank.append_mk, List.append_nil] at h1
    have h2 : ReachesIn (machA M) 1
        ⟨.nScan1, Tape.mk' (ListBlank.mk (encListRev S₁.reverse))
          (ListBlank.mk (a :: some true :: encList S₂ ++ [none, none] ++ out0.map some))⟩
        ⟨.nScan2, Tape.mk' (ListBlank.mk (a :: encListRev S₁.reverse))
          (ListBlank.mk (some true :: encList S₂ ++ [none, none] ++ out0.map some))⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk' (ListBlank.mk (encListRev S₁.reverse))
            (ListBlank.mk (a :: some true :: encList S₂ ++ [none, none] ++ out0.map some))).move .right =
          Tape.mk' (ListBlank.mk (a :: encListRev S₁.reverse))
            (ListBlank.mk (some true :: encList S₂ ++ [none, none] ++ out0.map some)) := by
        simp [Tape.move_right_mk']
      rw [← hm]
      exact step_move (by simp [machA])
    have h3 : ReachesIn (machA M) 1
        ⟨.nScan2, Tape.mk' (ListBlank.mk (a :: encListRev S₁.reverse))
          (ListBlank.mk (some true :: encList S₂ ++ [none, none] ++ out0.map some))⟩
        ⟨.nEmitTrueStep, Tape.mk' (ListBlank.mk (a :: encListRev S₁.reverse))
          (ListBlank.mk (some false :: encList S₂ ++ [none, none] ++ out0.map some))⟩ := by
      apply ReachesIn.single
      have hw : (Tape.mk' (ListBlank.mk (a :: encListRev S₁.reverse))
            (ListBlank.mk (some true :: encList S₂ ++ [none, none] ++ out0.map some))).write (some false) =
          Tape.mk' (ListBlank.mk (a :: encListRev S₁.reverse))
            (ListBlank.mk (some false :: encList S₂ ++ [none, none] ++ out0.map some)) := by
        simp [Tape.write_mk']
      rw [← hw]
      exact step_write (by simp [machA, Tape.mk'])
    have h4 : ReachesIn (machA M) 1
        ⟨.nEmitTrueStep, Tape.mk' (ListBlank.mk (a :: encListRev S₁.reverse))
          (ListBlank.mk (some false :: encList S₂ ++ [none, none] ++ out0.map some))⟩
        ⟨.goSep1 true true, Tape.mk' (ListBlank.mk (encListRev (S₁ ++ [(a, some false)]).reverse))
          (ListBlank.mk (encList S₂ ++ [none, none] ++ out0.map some))⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk' (ListBlank.mk (a :: encListRev S₁.reverse))
            (ListBlank.mk (some false :: encList S₂ ++ [none, none] ++ out0.map some))).move .right =
          Tape.mk' (ListBlank.mk (encListRev (S₁ ++ [(a, some false)]).reverse))
            (ListBlank.mk (encList S₂ ++ [none, none] ++ out0.map some)) := by
        simp [Tape.move_right_mk', encListRev_cons]
      rw [← hm]
      exact step_move (by simp [machA])
    have h5 := goSepAndEmit M true true (S₁ ++ [(a, some false)]) S₂ out0
      (by
        intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact hS₁2 p h
        · simp at h; subst h; simp)
      hS₂2
    simp only [↓reduceIte] at h5
    have hS'_eq : (S₁ ++ [(a, some false)]) ++ S₂ = S' := rfl
    have hS'_len : S'.length = (S₁ ++ (a, some true) :: S₂).length := by
      simp [S']
    have hS'_cnt : S'.countP (fun p => p.2 == some true) = k := by
      simp [S', List.countP_append] at hcnt ⊢
      omega
    have hS'_2 : ∀ p ∈ S', p.2 ≠ none := by
      intro p hp
      simp only [S', List.mem_append, List.mem_singleton] at hp
      rcases hp with (h | rfl) | h
      · exact hS₁2 p h
      · simp
      · exact hS₂2 p h
    rcases ih S' (out0 ++ [true]) hS'_2 hS'_cnt with ⟨trest, htrest, hrest⟩
    have hS'_map : S'.map (fun p => (p.1, some false)) =
        (S₁ ++ (a, some true) :: S₂).map (fun p => (p.1, some false)) := by
      simp [S']
    have hfield : (out0 ++ [true]) ++ field k = out0 ++ field (k + 1) := by
      simp [field, List.replicate_succ, List.append_assoc]
    rw [hS'_map, hfield] at hrest
    have hstart : encList (S₁ ++ (a, some true) :: S₂) ++ [none, none] ++ out0.map some =
        encList S₁ ++ (a :: some true :: encList S₂ ++ [none, none] ++ out0.map some) := by
      simp [encList_append, encList_cons, List.append_assoc]
    rw [hstart]
    have htot := ((((h1.trans h2).trans h3).trans h4).trans h5).trans hrest
    refine ⟨_, ?_, htot⟩
    rw [hS'_len] at htrest
    simp only [List.length_append, List.length_cons, List.length_nil] at htrest ⊢
    nlinarith

private theorem stageA_copyOut {s : ℕ} (M : Machine s) (rem : Word) :
    ∀ (Spre Smid Ssuf : List (Sym × Sym)) (out0 : Word),
      (∀ p ∈ Spre, p.1 = none ∧ p.2 = some false) →
      (∀ p ∈ Smid, p.2 = some false) →
      (∀ p ∈ Ssuf, p.1 = none ∧ p.2 = some false) →
      Smid.map Prod.fst = rem.map some →
      ∃ t ≤ (rem.length + 1) * (4 * (Spre ++ Smid ++ Ssuf).length + 2 * (out0.length + rem.length) + 12),
        ∃ Lfin : ListBlank Sym,
          ReachesIn (machA M) t
            ⟨.outScan1, Tape.mk' (ListBlank.mk [])
              (ListBlank.mk (encList (Spre ++ Smid ++ Ssuf) ++ [none, none] ++ out0.map some))⟩
            ⟨.haltA, Tape.mk' Lfin (ListBlank.mk ((out0 ++ rem).map some))⟩ := by
  induction rem with
  | nil =>
    intro Spre Smid Ssuf out0 hpre hmid hsuf hmap
    have hmid_nil : Smid = [] := by
      cases Smid with
      | nil => rfl
      | cons _ _ => simp at hmap
    subst hmid_nil
    let S := Spre ++ [] ++ Ssuf
    have hS : ∀ p ∈ S, p.1 = none ∧ p.2 = some false := by
      intro p hp
      simp only [S, List.append_nil, List.mem_append] at hp
      rcases hp with h | h
      · exact hpre p h
      · exact hsuf p h
    have h1 := pairScanRight (machA M) .outScan1 .outScan2 S
      (ListBlank.mk []) (ListBlank.mk (none :: none :: out0.map some))
      (fun p hp => by rw [(hS p hp).1]; rfl)
      (fun p hp => by rw [(hS p hp).2]; rfl)
    simp only [ListBlank.append_mk, List.append_nil] at h1
    have h2 : ReachesIn (machA M) 1
        ⟨.outScan1, Tape.mk' (ListBlank.mk (encListRev S.reverse))
          (ListBlank.mk (none :: none :: out0.map some))⟩
        ⟨.outScan2, Tape.mk' (ListBlank.mk (none :: encListRev S.reverse))
          (ListBlank.mk (none :: out0.map some))⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk' (ListBlank.mk (encListRev S.reverse))
            (ListBlank.mk (none :: none :: out0.map some))).move .right =
          Tape.mk' (ListBlank.mk (none :: encListRev S.reverse))
            (ListBlank.mk (none :: out0.map some)) := by
        simp [Tape.move_right_mk']
      rw [← hm]
      exact step_move (by simp [machA, Tape.mk'])
    have h3 : ReachesIn (machA M) 1
        ⟨.outScan2, Tape.mk' (ListBlank.mk (none :: encListRev S.reverse))
          (ListBlank.mk (none :: out0.map some))⟩
        ⟨.haltA, Tape.mk' (ListBlank.mk (none :: none :: encListRev S.reverse))
          (ListBlank.mk (out0.map some))⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk' (ListBlank.mk (none :: encListRev S.reverse))
            (ListBlank.mk (none :: out0.map some))).move .right =
          Tape.mk' (ListBlank.mk (none :: none :: encListRev S.reverse))
            (ListBlank.mk (out0.map some)) := by
        simp [Tape.move_right_mk']
      rw [← hm]
      exact step_move (by simp [machA, Tape.mk'])
    have htot := (h1.trans h2).trans h3
    have hstart : encList S ++ [none, none] ++ out0.map some =
        encList S ++ (none :: none :: out0.map some) := by simp [List.append_assoc]
    rw [hstart]
    refine ⟨_, ?_, _, by simpa using htot⟩
    simp only [S, List.length_nil, Nat.zero_add, List.append_nil]
    omega
  | cons b rem' ih =>
    intro Spre Smid Ssuf out0 hpre hmid hsuf hmap
    cases Smid with
    | nil => simp at hmap
    | cons p Smid' =>
      rcases p with ⟨a, c⟩
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases hmap with ⟨rfl, hmap'⟩
      have hc : c = some false := hmid (some b, c) List.mem_cons_self
      subst hc
      have h1 := pairScanRight (machA M) .outScan1 .outScan2 Spre
        (ListBlank.mk [])
        (ListBlank.mk (some b :: some false :: encList (Smid' ++ Ssuf) ++ [none, none] ++ out0.map some))
        (fun q hq => by rw [(hpre q hq).1]; rfl)
        (fun q hq => by rw [(hpre q hq).2]; rfl)
      simp only [ListBlank.append_mk, List.append_nil] at h1
      have h2 : ReachesIn (machA M) 1
          ⟨.outScan1, Tape.mk' (ListBlank.mk (encListRev Spre.reverse))
            (ListBlank.mk (some b :: some false :: encList (Smid' ++ Ssuf) ++ [none, none] ++ out0.map some))⟩
          ⟨.outEmitStep1 b, Tape.mk' (ListBlank.mk (encListRev Spre.reverse))
            (ListBlank.mk (none :: some false :: encList (Smid' ++ Ssuf) ++ [none, none] ++ out0.map some))⟩ := by
        apply ReachesIn.single
        have hw : (Tape.mk' (ListBlank.mk (encListRev Spre.reverse))
              (ListBlank.mk (some b :: some false :: encList (Smid' ++ Ssuf) ++ [none, none] ++ out0.map some))).write none =
            Tape.mk' (ListBlank.mk (encListRev Spre.reverse))
              (ListBlank.mk (none :: some false :: encList (Smid' ++ Ssuf) ++ [none, none] ++ out0.map some)) := by
          simp [Tape.write_mk']
        rw [← hw]
        exact step_write (by simp [machA, Tape.mk'])
      have h3 : ReachesIn (machA M) 1
          ⟨.outEmitStep1 b, Tape.mk' (ListBlank.mk (encListRev Spre.reverse))
            (ListBlank.mk (none :: some false :: encList (Smid' ++ Ssuf) ++ [none, none] ++ out0.map some))⟩
          ⟨.outEmitStep2 b, Tape.mk' (ListBlank.mk (none :: encListRev Spre.reverse))
            (ListBlank.mk (some false :: encList (Smid' ++ Ssuf) ++ [none, none] ++ out0.map some))⟩ := by
        apply ReachesIn.single
        have hm : (Tape.mk' (ListBlank.mk (encListRev Spre.reverse))
              (ListBlank.mk (none :: some false :: encList (Smid' ++ Ssuf) ++ [none, none] ++ out0.map some))).move .right =
            Tape.mk' (ListBlank.mk (none :: encListRev Spre.reverse))
              (ListBlank.mk (some false :: encList (Smid' ++ Ssuf) ++ [none, none] ++ out0.map some)) := by
          simp [Tape.move_right_mk']
        rw [← hm]
        exact step_move (by simp [machA])
      have h4 : ReachesIn (machA M) 1
          ⟨.outEmitStep2 b, Tape.mk' (ListBlank.mk (none :: encListRev Spre.reverse))
            (ListBlank.mk (some false :: encList (Smid' ++ Ssuf) ++ [none, none] ++ out0.map some))⟩
          ⟨.goSep1 b false, Tape.mk' (ListBlank.mk (encListRev (Spre ++ [(none, some false)]).reverse))
            (ListBlank.mk (encList (Smid' ++ Ssuf) ++ [none, none] ++ out0.map some))⟩ := by
        apply ReachesIn.single
        have hm : (Tape.mk' (ListBlank.mk (none :: encListRev Spre.reverse))
              (ListBlank.mk (some false :: encList (Smid' ++ Ssuf) ++ [none, none] ++ out0.map some))).move .right =
            Tape.mk' (ListBlank.mk (encListRev (Spre ++ [(none, some false)]).reverse))
              (ListBlank.mk (encList (Smid' ++ Ssuf) ++ [none, none] ++ out0.map some)) := by
          simp [Tape.move_right_mk', encListRev_cons]
        rw [← hm]
        exact step_move (by simp [machA])
      have h5 := goSepAndEmit M b false (Spre ++ [(none, some false)]) (Smid' ++ Ssuf) out0
        (by
          intro q hq
          rcases List.mem_append.mp hq with h | h
          · rw [(hpre q h).2]; simp
          · simp at h; subst h; simp)
        (by
          intro q hq
          rcases List.mem_append.mp hq with h | h
          · rw [hmid q (List.mem_cons_of_mem _ h)]; simp
          · rw [(hsuf q h).2]; simp)
      simp only [Bool.false_eq_true, ↓reduceIte] at h5
      have h5_assoc : (Spre ++ [(none, some false)]) ++ (Smid' ++ Ssuf) =
          (Spre ++ [(none, some false)]) ++ Smid' ++ Ssuf := by simp [List.append_assoc]
      rw [h5_assoc] at h5
      rcases ih (Spre ++ [(none, some false)]) Smid' Ssuf (out0 ++ [b])
        (by
          intro q hq
          rcases List.mem_append.mp hq with h | h
          · exact hpre q h
          · simp at h; subst h; exact ⟨rfl, rfl⟩)
        (fun q hq => hmid q (List.mem_cons_of_mem _ hq))
        hsuf hmap' with ⟨trest, htrest, Lfin, hrest⟩
      have hout : (out0 ++ [b]) ++ rem' = out0 ++ (b :: rem') := by simp [List.append_assoc]
      rw [hout] at hrest
      have hstart : encList (Spre ++ ((some b, some false) :: Smid') ++ Ssuf) ++ [none, none] ++ out0.map some =
          encList Spre ++ (some b :: some false :: encList (Smid' ++ Ssuf) ++ [none, none] ++ out0.map some) := by
        simp [encList_append, encList_cons, List.append_assoc]
      rw [hstart]
      have htot := ((((h1.trans h2).trans h3).trans h4).trans h5).trans hrest
      refine ⟨_, ?_, Lfin, htot⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at htrest ⊢
      have : (Spre.length + 1 + Smid'.length + Ssuf.length) = (Spre.length + (Smid'.length + 1) + Ssuf.length) := by omega
      nlinarith

private theorem split_rr_of_right₀ (rr : List (Sym × Sym)) (out : Word)
    (hr : ListBlank.mk (rr.map Prod.fst) = ListBlank.mk (out.map some)) :
    ∃ rrout rrpad : List (Sym × Sym),
      rr = rrout ++ rrpad ∧
      rrout.map Prod.fst = out.map some ∧
      (∀ p ∈ rrpad, p.1 = none) := by
  have hrel : BlankRel (rr.map Prod.fst) (out.map some) := Quotient.exact' hr
  have hext : ∃ d, rr.map Prod.fst = out.map some ++ List.replicate d none := by
    rcases hrel with ⟨d, hd⟩ | ⟨d, hd⟩
    · cases d with
      | zero => exact ⟨0, by simpa using hd.symm⟩
      | succ d' =>
        have hmem : (none : Sym) ∈ out.map some := by
          rw [hd]
          exact List.mem_append_right _ (List.mem_replicate.mpr ⟨Nat.succ_ne_zero _, rfl⟩)
        rcases List.mem_map.mp hmem with ⟨_, _, hcontra⟩
        cases hcontra
    · exact ⟨d, hd⟩
  rcases hext with ⟨d, hd⟩
  refine ⟨rr.take out.length, rr.drop out.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · rw [List.map_take, hd]
    have hlen : (out.map some).length = out.length := List.length_map ..
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · intro p hp
    have hmem : p.1 ∈ (rr.drop out.length).map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [List.map_drop, hd] at hmem
    have hlen : (out.map some).length = out.length := List.length_map ..
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append] at hmem
    exact (List.mem_replicate.mp hmem).2

private theorem stageA_run {s : ℕ} (M : Machine s) (n steps : ℕ) (out : Word)
    (z : TM0.Cfg Sym (Fin (s + 1)))
    (hreach : ReachesIn M steps (TM0.init ((List.replicate n true).map some)) z)
    (hhalt : TM0.step M z = none)
    (hright : z.Tape.right₀ = ListBlank.mk (out.map some)) :
    out.length ≤ n + 1 + steps ∧
    ∃ t ≤ 100 * (n + steps + 2) ^ 2,
      ∃ zA : TM0.Cfg Sym (StateA s),
        ReachesIn (machA M) t (TM0.init ((List.replicate n true).map some)) zA ∧
        TM0.step (machA M) zA = none ∧
        zA.Tape.right₀ = ListBlank.mk ((field n ++ out).map some) := by
  rcases stageA_phase1 M n with ⟨t1, ht1, hph1⟩
  obtain ⟨hinv0, ht1_0⟩ := trackInv_init n
  rcases sim_iter M n steps (TM0.init ((List.replicate n true).map some)) z
    (Tape.mk₂ [] (initVirtual n)) 0 hreach ht1_0 hinv0 with ⟨Tz, t2, ht2, hph2, htz1, hinvz⟩
  simp only [Nat.zero_add] at hinvz
  rcases hinvz with ⟨ll, rr, rfl, hrr_ne, hll2, hrr2, hcnt, hlen⟩
  have hMnone : M z.q (encTape (Tape.mk₂ ll rr)).head = none := by
    have hhd : (encTape (Tape.mk₂ ll rr)).head = z.Tape.head := by
      rw [encTape_head]
      have := congrArg Tape.head htz1
      simpa [track1, Tape.map] using this
    rw [hhd]
    simp only [TM0.step, Option.map_eq_none_iff] at hhalt
    exact hhalt
  have htrigger : ReachesIn (machA M) 1
      ⟨.sim z.q, encTape (Tape.mk₂ ll rr)⟩
      ⟨.clearLRead2, (Tape.mk' (ListBlank.mk (encListRev ll)) (ListBlank.mk (encList rr))).move .left⟩ := by
    apply ReachesIn.single
    rw [← encTape_mk₂]
    exact step_move (by simp [machA, hMnone])
  have hclear := clearLeft_loop M ll rr hll2
  let S : List (Sym × Sym) := ll.reverse.map (fun p => ((none : Sym), p.2)) ++ rr
  have hS_len : S.length = ll.length + rr.length := by simp [S]
  have hS_2 : ∀ p ∈ S, p.2 ≠ none := by
    intro p hp
    simp only [S, List.mem_append, List.mem_map, List.mem_reverse] at hp
    rcases hp with ⟨q, hq, rfl⟩ | h
    · exact hll2 q hq
    · exact hrr2 p h
  have hS_cnt : S.countP (fun p => p.2 == some true) = n := by
    rw [show S = ll.reverse.map (fun p : Sym × Sym => ((none : Sym), p.2)) ++ rr from rfl,
      List.countP_append, List.countP_map]
    rw [List.countP_append] at hcnt
    exact hcnt
  have hpad_nil : ListBlank.mk (encList S) =
      ListBlank.mk (encList S ++ [none, none] ++ ([] : Word).map some) := by
    simp only [List.map_nil, List.append_nil]
    exact Quotient.sound' (Or.inl ⟨2, rfl⟩)
  rcases stageA_copyN M n S [] hS_2 hS_cnt with ⟨tN, htN, hcopyN⟩
  rw [← hpad_nil] at hcopyN
  simp only [List.nil_append] at hcopyN
  have hrr_right₀ : ListBlank.mk (rr.map Prod.fst) = ListBlank.mk (out.map some) := by
    have h := congrArg Tape.right₀ htz1
    rw [hright, track1, Tape.map_mk₂] at h
    simpa [Tape.mk₂] using h
  rcases split_rr_of_right₀ rr out hrr_right₀ with ⟨rrout, rrpad, hrreq, hro_map, hrp_none⟩
  let Spre : List (Sym × Sym) := (ll.reverse.map (fun p => ((none : Sym), p.2))).map (fun p => (p.1, some false))
  let Smid := rrout.map (fun p => (p.1, some false))
  let Ssuf := rrpad.map (fun p => (p.1, some false))
  have hSmap_eq : S.map (fun p => (p.1, some false)) = Spre ++ Smid ++ Ssuf := by
    simp [S, Spre, Smid, Ssuf, hrreq, List.append_assoc]
  rcases stageA_copyOut M out Spre Smid Ssuf (field n)
    (by
      intro p hp
      simp only [Spre, List.mem_map] at hp
      rcases hp with ⟨_, ⟨_, _, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩)
    (by
      intro p hp
      simp only [Smid, List.mem_map] at hp
      rcases hp with ⟨_, _, rfl⟩
      rfl)
    (by
      intro p hp
      simp only [Ssuf, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      exact ⟨hrp_none q hq, rfl⟩)
    (by
      rw [List.map_map]
      exact hro_map) with ⟨tOut, htOut, Lfin, hcopyOut⟩
  rw [← hSmap_eq] at hcopyOut
  have htot := ((((hph1.trans hph2).trans htrigger).trans hclear).trans hcopyN).trans hcopyOut
  have hout_le : out.length ≤ rr.length := by
    have := congrArg List.length hro_map
    simp only [List.length_map] at this
    have := congrArg List.length hrreq
    simp only [List.length_append] at this
    omega
  have hS_bound : S.length ≤ n + 1 + steps := by omega
  have hS3_len : (Spre ++ Smid ++ Ssuf).length = S.length := by
    rw [← hSmap_eq, List.length_map]
  rw [hS3_len] at htOut
  have hfield_len : (field n).length = n + 1 := by simp [field]
  rw [hfield_len] at htOut
  simp only [List.length_nil, Nat.zero_add] at htN
  refine ⟨by omega, _, ?_, ⟨.haltA, Tape.mk' Lfin (ListBlank.mk ((field n ++ out).map some))⟩,
    by simpa using htot, rfl, Tape.mk'_right₀ _ _⟩
  nlinarith

/-! ### Part 4: Stage B — fixed TM0 post-processor transforming field n ++ C.code into (negProg C).code -/

private inductive Op
  | constBit (b : Bool)
  | fieldOnes (idx : Fin 4)
  | tailG

private def progB (j : Fin 18) : Op :=
  match j.val with
  | 0 => .constBit true
  | 1 => .fieldOnes 1
  | 2 => .constBit false
  | 3 => .fieldOnes 0
  | 4 => .fieldOnes 1
  | 5 => .constBit false
  | 6 => .constBit true
  | 7 => .fieldOnes 3
  | 8 => .constBit false
  | 9 => .tailG
  | 10 => .constBit false
  | 11 => .fieldOnes 2
  | 12 => .constBit false
  | 13 => .fieldOnes 2
  | 14 => .constBit false
  | 15 => .fieldOnes 0
  | 16 => .fieldOnes 1
  | _ => .constBit false

private def opOut (n k_anc q m : ℕ) (G : Word) : Op → Word
  | .constBit b => [b]
  | .fieldOnes idx =>
    match idx.val with
    | 0 => List.replicate n true
    | 1 => List.replicate k_anc true
    | 2 => List.replicate q true
    | _ => List.replicate m true
  | .tailG => G

private inductive StateB
  | bInit
  | bShiftStep (b : Bool)
  | bShiftWrite (b : Bool)
  | bShiftRewind
  | bDispatch (pc : Fin 19)
  | bConstScanW (b : Bool) (j : Fin 18)
  | bConstEmit (b : Bool) (j : Fin 18)
  | bConstRetOut (j : Fin 18)
  | bConstRetW (j : Fin 18)
  | bSkipFalse (rem : Fin 5) (isTail : Bool) (j : Fin 18)
  | bCopyStep (b isTail : Bool) (j : Fin 18)
  | bCopyScanW (b isTail : Bool) (j : Fin 18)
  | bCopyEmit (b isTail : Bool) (j : Fin 18)
  | bCopyRetOut (b isTail : Bool) (j : Fin 18)
  | bCopyRetW (b isTail : Bool) (j : Fin 18)
  | bCopyAdvance (isTail : Bool) (j : Fin 18)
  | bFinishScan
  | bHalt

private instance : Inhabited StateB := ⟨.bInit⟩

private instance : Finite StateB := by
  let f : StateB → Fin 18 × Fin 19 × Fin 18 × Fin 5 × Bool × Bool := fun
    | .bInit => (0, 0, 0, 0, false, false)
    | .bShiftStep b => (1, 0, 0, 0, b, false)
    | .bShiftWrite b => (2, 0, 0, 0, b, false)
    | .bShiftRewind => (3, 0, 0, 0, false, false)
    | .bDispatch pc => (4, pc, 0, 0, false, false)
    | .bConstScanW b j => (5, 0, j, 0, b, false)
    | .bConstEmit b j => (6, 0, j, 0, b, false)
    | .bConstRetOut j => (7, 0, j, 0, false, false)
    | .bConstRetW j => (8, 0, j, 0, false, false)
    | .bSkipFalse rem isTail j => (9, 0, j, rem, false, isTail)
    | .bCopyStep b isTail j => (10, 0, j, 0, b, isTail)
    | .bCopyScanW b isTail j => (11, 0, j, 0, b, isTail)
    | .bCopyEmit b isTail j => (12, 0, j, 0, b, isTail)
    | .bCopyRetOut b isTail j => (13, 0, j, 0, b, isTail)
    | .bCopyRetW b isTail j => (14, 0, j, 0, b, isTail)
    | .bCopyAdvance isTail j => (15, 0, j, 0, false, isTail)
    | .bFinishScan => (16, 0, 0, 0, false, false)
    | .bHalt => (17, 0, 0, 0, false, false)
  let g : Fin 18 × Fin 19 × Fin 18 × Fin 5 × Bool × Bool → StateB := fun
    | (⟨0, _⟩, _, _, _, _, _) => .bInit
    | (⟨1, _⟩, _, _, _, b, _) => .bShiftStep b
    | (⟨2, _⟩, _, _, _, b, _) => .bShiftWrite b
    | (⟨3, _⟩, _, _, _, _, _) => .bShiftRewind
    | (⟨4, _⟩, pc, _, _, _, _) => .bDispatch pc
    | (⟨5, _⟩, _, j, _, b, _) => .bConstScanW b j
    | (⟨6, _⟩, _, j, _, b, _) => .bConstEmit b j
    | (⟨7, _⟩, _, j, _, _, _) => .bConstRetOut j
    | (⟨8, _⟩, _, j, _, _, _) => .bConstRetW j
    | (⟨9, _⟩, _, j, rem, _, isTail) => .bSkipFalse rem isTail j
    | (⟨10, _⟩, _, j, _, b, isTail) => .bCopyStep b isTail j
    | (⟨11, _⟩, _, j, _, b, isTail) => .bCopyScanW b isTail j
    | (⟨12, _⟩, _, j, _, b, isTail) => .bCopyEmit b isTail j
    | (⟨13, _⟩, _, j, _, b, isTail) => .bCopyRetOut b isTail j
    | (⟨14, _⟩, _, j, _, b, isTail) => .bCopyRetW b isTail j
    | (⟨15, _⟩, _, j, _, _, isTail) => .bCopyAdvance isTail j
    | (⟨16, _⟩, _, _, _, _, _) => .bFinishScan
    | (⟨17, _⟩, _, _, _, _, _) => .bHalt
    | _ => .bInit
  exact Finite.of_injective f (Function.LeftInverse.injective (g := g) (fun x => by cases x <;> rfl))

private def machB : TM0.Machine Sym StateB
  | .bInit, some b => some (.bShiftStep b, .write none)
  | .bInit, none => none
  | .bShiftStep b, _ => some (.bShiftWrite b, .move .right)
  | .bShiftWrite b, some b' => some (.bShiftStep b', .write (some b))
  | .bShiftWrite b, none => some (.bShiftRewind, .write (some b))
  | .bShiftRewind, some _ => some (.bShiftRewind, .move .left)
  | .bShiftRewind, none => some (.bDispatch 0, .write none)
  | .bDispatch pc, _ =>
    Fin.lastCases
      (some (.bFinishScan, .move .right))
      (fun j =>
        match progB j with
        | .constBit b => some (.bConstScanW b j, .move .right)
        | .fieldOnes idx => some (.bSkipFalse ⟨idx.val, by omega⟩ false j, .move .right)
        | .tailG => some (.bSkipFalse ⟨4, by omega⟩ true j, .move .right))
      pc
  | .bConstScanW b j, some _ => some (.bConstScanW b j, .move .right)
  | .bConstScanW b j, none => some (.bConstEmit b j, .move .right)
  | .bConstEmit b j, some _ => some (.bConstEmit b j, .move .right)
  | .bConstEmit b j, none => some (.bConstRetOut j, .write (some b))
  | .bConstRetOut j, some _ => some (.bConstRetOut j, .move .left)
  | .bConstRetOut j, none => some (.bConstRetW j, .move .left)
  | .bConstRetW j, some _ => some (.bConstRetW j, .move .left)
  | .bConstRetW j, none => some (.bDispatch j.succ, .write none)
  | .bSkipFalse ⟨0, _⟩ false j, some true => some (.bCopyStep true false j, .write none)
  | .bSkipFalse ⟨0, _⟩ false j, some false => some (.bConstRetW j, .move .left)
  | .bSkipFalse ⟨0, _⟩ false _, none => none
  | .bSkipFalse ⟨0, _⟩ true j, some b => some (.bCopyStep b true j, .write none)
  | .bSkipFalse ⟨0, _⟩ true j, none => some (.bConstRetW j, .move .left)
  | .bSkipFalse ⟨r + 1, hr⟩ isTail j, some true =>
    some (.bSkipFalse ⟨r + 1, hr⟩ isTail j, .move .right)
  | .bSkipFalse ⟨r + 1, hr⟩ isTail j, some false =>
    some (.bSkipFalse ⟨r, Nat.lt_of_succ_lt hr⟩ isTail j, .move .right)
  | .bSkipFalse ⟨_ + 1, _⟩ _ _, none => none
  | .bCopyStep b isTail j, _ => some (.bCopyScanW b isTail j, .move .right)
  | .bCopyScanW b isTail j, some _ => some (.bCopyScanW b isTail j, .move .right)
  | .bCopyScanW b isTail j, none => some (.bCopyEmit b isTail j, .move .right)
  | .bCopyEmit b isTail j, some _ => some (.bCopyEmit b isTail j, .move .right)
  | .bCopyEmit b isTail j, none => some (.bCopyRetOut b isTail j, .write (some b))
  | .bCopyRetOut b isTail j, some _ => some (.bCopyRetOut b isTail j, .move .left)
  | .bCopyRetOut b isTail j, none => some (.bCopyRetW b isTail j, .move .left)
  | .bCopyRetW b isTail j, some _ => some (.bCopyRetW b isTail j, .move .left)
  | .bCopyRetW b isTail j, none => some (.bCopyAdvance isTail j, .write (some b))
  | .bCopyAdvance isTail j, _ => some (.bSkipFalse 0 isTail j, .move .right)
  | .bFinishScan, some _ => some (.bFinishScan, .move .right)
  | .bFinishScan, none => some (.bHalt, .move .right)
  | .bHalt, _ => none

private theorem bShift_loop (rest : Word) :
    ∀ (b : Bool) (pre : Word) (L : ListBlank Sym),
      ReachesIn machB (2 * rest.length + 1)
        ⟨.bShiftWrite b, Tape.mk'
          (ListBlank.append (pre.reverse.map some) (L.cons none))
          (ListBlank.mk (rest.map some))⟩
        ⟨.bShiftRewind, (Tape.mk'
          (ListBlank.append ((pre ++ [b] ++ rest).reverse.map some) (L.cons none))
          (ListBlank.mk [])).move .left⟩ := by
  induction rest with
  | nil =>
    intro b pre L
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.map_nil, List.append_nil]
    apply ReachesIn.single
    have hw : (Tape.mk' (ListBlank.append (pre.reverse.map some) (L.cons none))
          (ListBlank.mk [])).write (some b) =
        (Tape.mk' (ListBlank.append ((pre ++ [b]).reverse.map some) (L.cons none))
          (ListBlank.mk [])).move .left := by
      simp [Tape.write_mk', Tape.move_left_mk', ListBlank.append]
    rw [← hw]
    exact step_write (by simp [machB, Tape.mk'])
  | cons b' rest' ih =>
    intro b pre L
    have h1 : ReachesIn machB 1
        ⟨.bShiftWrite b, Tape.mk'
          (ListBlank.append (pre.reverse.map some) (L.cons none))
          (ListBlank.mk (some b' :: rest'.map some))⟩
        ⟨.bShiftStep b', Tape.mk'
          (ListBlank.append (pre.reverse.map some) (L.cons none))
          (ListBlank.mk (some b :: rest'.map some))⟩ := by
      apply ReachesIn.single
      have hw : (Tape.mk' (ListBlank.append (pre.reverse.map some) (L.cons none))
            (ListBlank.mk (some b' :: rest'.map some))).write (some b) =
          Tape.mk' (ListBlank.append (pre.reverse.map some) (L.cons none))
            (ListBlank.mk (some b :: rest'.map some)) := by
        simp [Tape.write_mk']
      rw [← hw]
      exact step_write (by simp [machB, Tape.mk'])
    have h2 : ReachesIn machB 1
        ⟨.bShiftStep b', Tape.mk'
          (ListBlank.append (pre.reverse.map some) (L.cons none))
          (ListBlank.mk (some b :: rest'.map some))⟩
        ⟨.bShiftWrite b', Tape.mk'
          (ListBlank.append ((pre ++ [b]).reverse.map some) (L.cons none))
          (ListBlank.mk (rest'.map some))⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk' (ListBlank.append (pre.reverse.map some) (L.cons none))
            (ListBlank.mk (some b :: rest'.map some))).move .right =
          Tape.mk' (ListBlank.append ((pre ++ [b]).reverse.map some) (L.cons none))
            (ListBlank.mk (rest'.map some)) := by
        simp [Tape.move_right_mk', ListBlank.append]
      rw [← hm]
      exact step_move (by simp [machB])
    have h3 := ih b' (pre ++ [b]) L
    have htot := (h1.trans h2).trans h3
    have hlen : 1 + 1 + (2 * rest'.length + 1) = 2 * (b' :: rest').length + 1 := by simp; omega
    have happ : (pre ++ [b]) ++ [b'] ++ rest' = pre ++ [b] ++ (b' :: rest') := by
      simp [List.append_assoc]
    rw [hlen, happ] at htot
    exact htot

private theorem bShift_init (b0 : Bool) (rest : Word) (L : ListBlank Sym) :
    let W := b0 :: rest
    ReachesIn machB (3 * W.length + 2)
      ⟨.bInit, Tape.mk' L (ListBlank.mk (W.map some))⟩
      ⟨.bDispatch 0, Tape.mk' L (ListBlank.mk (none :: W.map some))⟩ := by
  intro W
  have h1 : ReachesIn machB 1
      ⟨.bInit, Tape.mk' L (ListBlank.mk (some b0 :: rest.map some))⟩
      ⟨.bShiftStep b0, Tape.mk' L (ListBlank.mk (none :: rest.map some))⟩ := by
    apply ReachesIn.single
    have hw : (Tape.mk' L (ListBlank.mk (some b0 :: rest.map some))).write none =
        Tape.mk' L (ListBlank.mk (none :: rest.map some)) := by
      simp [Tape.write_mk']
    rw [← hw]
    exact step_write (by simp [machB, Tape.mk'])
  have h2 : ReachesIn machB 1
      ⟨.bShiftStep b0, Tape.mk' L (ListBlank.mk (none :: rest.map some))⟩
      ⟨.bShiftWrite b0, Tape.mk' (ListBlank.append (([] : Word).reverse.map some) (L.cons none))
        (ListBlank.mk (rest.map some))⟩ := by
    apply ReachesIn.single
    simp only [List.reverse_nil, List.map_nil, ListBlank.append]
    have hm : (Tape.mk' L (ListBlank.mk (none :: rest.map some))).move .right =
        Tape.mk' (L.cons none) (ListBlank.mk (rest.map some)) := by
      simp [Tape.move_right_mk']
    rw [← hm]
    exact step_move (by simp [machB])
  have h3 := bShift_loop rest b0 [] L
  simp only [List.nil_append, List.singleton_append] at h3
  have h4 := reaches_scanLeft machB .bShiftRewind (W.reverse.map some) (L.cons none) (ListBlank.mk [])
    (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
      rfl)
  have hrevW : (W.reverse.map some).reverse = W.map some := by
    rw [← List.map_reverse, List.reverse_reverse]
  rw [hrevW] at h4
  simp only [ListBlank.append_mk, List.append_nil, List.length_map, List.length_reverse] at h4
  have h4_end : (Tape.mk' (L.cons none) (ListBlank.mk (W.map some))).move .left =
      Tape.mk' L (ListBlank.mk (none :: W.map some)) := by
    simp [Tape.move_left_mk']
  rw [h4_end] at h4
  have h5 : ReachesIn machB 1
      ⟨.bShiftRewind, Tape.mk' L (ListBlank.mk (none :: W.map some))⟩
      ⟨.bDispatch 0, Tape.mk' L (ListBlank.mk (none :: W.map some))⟩ := by
    apply ReachesIn.single
    have hw : (Tape.mk' L (ListBlank.mk (none :: W.map some))).write none =
        Tape.mk' L (ListBlank.mk (none :: W.map some)) := by
      simp [Tape.write_mk']
    rw [← hw]
    exact step_write (by simp [machB, Tape.mk'])
  have htot := (((h1.trans h2).trans h3).trans h4).trans h5
  have hlen : 1 + 1 + (2 * rest.length + 1) + W.length + 1 = 3 * W.length + 2 := by
    simp [W]; omega
  rwa [hlen] at htot

private theorem bConst_run (b : Bool) (j : Fin 18) (W out0 : Word) (L : ListBlank Sym) :
    ReachesIn machB (2 * W.length + 2 * out0.length + 5)
      ⟨.bConstScanW b j, Tape.mk' (L.cons none)
        (ListBlank.mk (W.map some ++ [none] ++ out0.map some))⟩
      ⟨.bDispatch j.succ, Tape.mk' L
        (ListBlank.mk (none :: W.map some ++ [none] ++ (out0 ++ [b]).map some))⟩ := by
  have h1 := reaches_scanRight machB (.bConstScanW b j) (W.map some) (L.cons none)
    (ListBlank.mk (none :: out0.map some))
    (by intro x hx; rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; rfl)
  simp only [ListBlank.append_mk, List.length_map] at h1
  have h2 : ReachesIn machB 1
      ⟨.bConstScanW b j, Tape.mk' (ListBlank.append (W.map some).reverse (L.cons none))
        (ListBlank.mk (none :: out0.map some))⟩
      ⟨.bConstEmit b j, Tape.mk' ((ListBlank.append (W.map some).reverse (L.cons none)).cons none)
        (ListBlank.mk (out0.map some))⟩ := by
    apply ReachesIn.single
    have hm : (Tape.mk' (ListBlank.append (W.map some).reverse (L.cons none))
          (ListBlank.mk (none :: out0.map some))).move .right =
        Tape.mk' ((ListBlank.append (W.map some).reverse (L.cons none)).cons none)
          (ListBlank.mk (out0.map some)) := by
      simp [Tape.move_right_mk']
    rw [← hm]
    exact step_move (by simp [machB, Tape.mk'])
  have h3 := reaches_scanRight machB (.bConstEmit b j) (out0.map some)
    ((ListBlank.append (W.map some).reverse (L.cons none)).cons none) (ListBlank.mk [])
    (by intro x hx; rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; rfl)
  simp only [ListBlank.append_mk, List.append_nil, List.length_map] at h3
  have h4 : ReachesIn machB 1
      ⟨.bConstEmit b j, Tape.mk'
        (ListBlank.append (out0.map some).reverse
          ((ListBlank.append (W.map some).reverse (L.cons none)).cons none))
        (ListBlank.mk [])⟩
      ⟨.bConstRetOut j, (Tape.mk'
        (ListBlank.append (some b :: (out0.map some).reverse)
          ((ListBlank.append (W.map some).reverse (L.cons none)).cons none))
        (ListBlank.mk [])).move .left⟩ := by
    apply ReachesIn.single
    have hw : (Tape.mk'
          (ListBlank.append (out0.map some).reverse
            ((ListBlank.append (W.map some).reverse (L.cons none)).cons none))
          (ListBlank.mk [])).write (some b) =
        (Tape.mk'
          (ListBlank.append (some b :: (out0.map some).reverse)
            ((ListBlank.append (W.map some).reverse (L.cons none)).cons none))
          (ListBlank.mk [])).move .left := by
      simp [Tape.write_mk', Tape.move_left_mk', ListBlank.append]
    rw [← hw]
    exact step_write (by simp [machB, Tape.mk'])
  have h5 := reaches_scanLeft machB (.bConstRetOut j) (some b :: (out0.map some).reverse)
    ((ListBlank.append (W.map some).reverse (L.cons none)).cons none) (ListBlank.mk [])
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_reverse, List.mem_map] at hx
      rcases hx with rfl | ⟨c, _, rfl⟩ <;> rfl)
  have hrev_out : (some b :: (out0.map some).reverse).reverse = (out0 ++ [b]).map some := by
    simp [List.map_append]
  rw [hrev_out] at h5
  simp only [ListBlank.append_mk, List.append_nil, List.length_cons, List.length_reverse,
    List.length_map] at h5
  have h5_end : (Tape.mk' ((ListBlank.append (W.map some).reverse (L.cons none)).cons none)
        (ListBlank.mk ((out0 ++ [b]).map some))).move .left =
      Tape.mk' (ListBlank.append (W.map some).reverse (L.cons none))
        (ListBlank.mk (none :: (out0 ++ [b]).map some)) := by
    simp [Tape.move_left_mk']
  rw [h5_end] at h5
  have h6 : ReachesIn machB 1
      ⟨.bConstRetOut j, Tape.mk' (ListBlank.append (W.map some).reverse (L.cons none))
        (ListBlank.mk (none :: (out0 ++ [b]).map some))⟩
      ⟨.bConstRetW j, (Tape.mk' (ListBlank.append (W.map some).reverse (L.cons none))
        (ListBlank.mk (none :: (out0 ++ [b]).map some))).move .left⟩ := by
    apply ReachesIn.single
    exact step_move (by simp [machB, Tape.mk'])
  have h7 := reaches_scanLeft machB (.bConstRetW j) (W.map some).reverse (L.cons none)
    (ListBlank.mk (none :: (out0 ++ [b]).map some))
    (by intro x hx; rw [List.mem_reverse] at hx; rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; rfl)
  simp only [List.reverse_reverse, ListBlank.append_mk, List.length_reverse, List.length_map] at h7
  have h7_end : (Tape.mk' (L.cons none)
        (ListBlank.mk (W.map some ++ (none :: (out0 ++ [b]).map some)))).move .left =
      Tape.mk' L (ListBlank.mk (none :: W.map some ++ [none] ++ (out0 ++ [b]).map some)) := by
    simp [Tape.move_left_mk', List.append_assoc]
  rw [h7_end] at h7
  have h8 : ReachesIn machB 1
      ⟨.bConstRetW j, Tape.mk' L
        (ListBlank.mk (none :: W.map some ++ [none] ++ (out0 ++ [b]).map some))⟩
      ⟨.bDispatch j.succ, Tape.mk' L
        (ListBlank.mk (none :: W.map some ++ [none] ++ (out0 ++ [b]).map some))⟩ := by
    apply ReachesIn.single
    have hw : (Tape.mk' L (ListBlank.mk (none :: W.map some ++ [none] ++ (out0 ++ [b]).map some))).write none =
        Tape.mk' L (ListBlank.mk (none :: W.map some ++ [none] ++ (out0 ++ [b]).map some)) := by
      simp [Tape.write_mk']
    rw [← hw]
    exact step_write (by simp [machB, Tape.mk'])
  have htot := ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8
  have hlen : W.length + 1 + out0.length + 1 + (out0.length + 1) + 1 + W.length + 1 =
      2 * W.length + 2 * out0.length + 5 := by omega
  have hstart : W.map some ++ [none] ++ out0.map some = W.map some ++ (none :: out0.map some) := by
    simp [List.append_assoc]
  rw [hlen, ← hstart] at htot
  exact htot

private theorem bCopyOneBit (b isTail : Bool) (j : Fin 18) (W₁ W₂ out0 : Word) (L : ListBlank Sym) :
    ReachesIn machB (2 * W₂.length + 2 * out0.length + 7)
      ⟨.bCopyStep b isTail j, Tape.mk'
        (ListBlank.append (W₁.map some).reverse (L.cons none))
        (ListBlank.mk (none :: W₂.map some ++ [none] ++ out0.map some))⟩
      ⟨.bSkipFalse 0 isTail j, Tape.mk'
        (ListBlank.append ((W₁ ++ [b]).map some).reverse (L.cons none))
        (ListBlank.mk (W₂.map some ++ [none] ++ (out0 ++ [b]).map some))⟩ := by
  let L₁ := (ListBlank.append (W₁.map some).reverse (L.cons none)).cons none
  have h1 : ReachesIn machB 1
      ⟨.bCopyStep b isTail j, Tape.mk'
        (ListBlank.append (W₁.map some).reverse (L.cons none))
        (ListBlank.mk (none :: W₂.map some ++ [none] ++ out0.map some))⟩
      ⟨.bCopyScanW b isTail j, Tape.mk' L₁
        (ListBlank.mk (W₂.map some ++ (none :: out0.map some)))⟩ := by
    apply ReachesIn.single
    have hm : (Tape.mk' (ListBlank.append (W₁.map some).reverse (L.cons none))
          (ListBlank.mk (none :: W₂.map some ++ [none] ++ out0.map some))).move .right =
        Tape.mk' L₁ (ListBlank.mk (W₂.map some ++ (none :: out0.map some))) := by
      simp [L₁, Tape.move_right_mk', List.append_assoc]
    rw [← hm]
    exact step_move (by simp [machB])
  have h2 := reaches_scanRight machB (.bCopyScanW b isTail j) (W₂.map some) L₁
    (ListBlank.mk (none :: out0.map some))
    (by intro x hx; rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; rfl)
  simp only [ListBlank.append_mk, List.length_map] at h2
  have h3 : ReachesIn machB 1
      ⟨.bCopyScanW b isTail j, Tape.mk' (ListBlank.append (W₂.map some).reverse L₁)
        (ListBlank.mk (none :: out0.map some))⟩
      ⟨.bCopyEmit b isTail j, Tape.mk' ((ListBlank.append (W₂.map some).reverse L₁).cons none)
        (ListBlank.mk (out0.map some))⟩ := by
    apply ReachesIn.single
    have hm : (Tape.mk' (ListBlank.append (W₂.map some).reverse L₁)
          (ListBlank.mk (none :: out0.map some))).move .right =
        Tape.mk' ((ListBlank.append (W₂.map some).reverse L₁).cons none)
          (ListBlank.mk (out0.map some)) := by
      simp [Tape.move_right_mk']
    rw [← hm]
    exact step_move (by simp [machB, Tape.mk'])
  have h4 := reaches_scanRight machB (.bCopyEmit b isTail j) (out0.map some)
    ((ListBlank.append (W₂.map some).reverse L₁).cons none) (ListBlank.mk [])
    (by intro x hx; rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; rfl)
  simp only [ListBlank.append_mk, List.append_nil, List.length_map] at h4
  have h5 : ReachesIn machB 1
      ⟨.bCopyEmit b isTail j, Tape.mk'
        (ListBlank.append (out0.map some).reverse
          ((ListBlank.append (W₂.map some).reverse L₁).cons none))
        (ListBlank.mk [])⟩
      ⟨.bCopyRetOut b isTail j, (Tape.mk'
        (ListBlank.append (some b :: (out0.map some).reverse)
          ((ListBlank.append (W₂.map some).reverse L₁).cons none))
        (ListBlank.mk [])).move .left⟩ := by
    apply ReachesIn.single
    have hw : (Tape.mk'
          (ListBlank.append (out0.map some).reverse
            ((ListBlank.append (W₂.map some).reverse L₁).cons none))
          (ListBlank.mk [])).write (some b) =
        (Tape.mk'
          (ListBlank.append (some b :: (out0.map some).reverse)
            ((ListBlank.append (W₂.map some).reverse L₁).cons none))
          (ListBlank.mk [])).move .left := by
      simp [Tape.write_mk', Tape.move_left_mk', ListBlank.append]
    rw [← hw]
    exact step_write (by simp [machB, Tape.mk'])
  have h6 := reaches_scanLeft machB (.bCopyRetOut b isTail j) (some b :: (out0.map some).reverse)
    ((ListBlank.append (W₂.map some).reverse L₁).cons none) (ListBlank.mk [])
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_reverse, List.mem_map] at hx
      rcases hx with rfl | ⟨c, _, rfl⟩ <;> rfl)
  have hrev_out : (some b :: (out0.map some).reverse).reverse = (out0 ++ [b]).map some := by
    simp [List.map_append]
  rw [hrev_out] at h6
  simp only [ListBlank.append_mk, List.append_nil, List.length_cons, List.length_reverse,
    List.length_map] at h6
  have h6_end : (Tape.mk' ((ListBlank.append (W₂.map some).reverse L₁).cons none)
        (ListBlank.mk ((out0 ++ [b]).map some))).move .left =
      Tape.mk' (ListBlank.append (W₂.map some).reverse L₁)
        (ListBlank.mk (none :: (out0 ++ [b]).map some)) := by
    simp [Tape.move_left_mk']
  rw [h6_end] at h6
  have h7 : ReachesIn machB 1
      ⟨.bCopyRetOut b isTail j, Tape.mk' (ListBlank.append (W₂.map some).reverse L₁)
        (ListBlank.mk (none :: (out0 ++ [b]).map some))⟩
      ⟨.bCopyRetW b isTail j, (Tape.mk' (ListBlank.append (W₂.map some).reverse L₁)
        (ListBlank.mk (none :: (out0 ++ [b]).map some))).move .left⟩ := by
    apply ReachesIn.single
    exact step_move (by simp [machB, Tape.mk'])
  have h8 := reaches_scanLeft machB (.bCopyRetW b isTail j) (W₂.map some).reverse L₁
    (ListBlank.mk (none :: (out0 ++ [b]).map some))
    (by intro x hx; rw [List.mem_reverse] at hx; rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; rfl)
  simp only [List.reverse_reverse, ListBlank.append_mk, List.length_reverse, List.length_map] at h8
  have h8_end : (Tape.mk' L₁ (ListBlank.mk (W₂.map some ++ (none :: (out0 ++ [b]).map some)))).move .left =
      Tape.mk' (ListBlank.append (W₁.map some).reverse (L.cons none))
        (ListBlank.mk (none :: W₂.map some ++ [none] ++ (out0 ++ [b]).map some)) := by
    simp [L₁, Tape.move_left_mk', List.append_assoc]
  rw [h8_end] at h8
  have h9 : ReachesIn machB 1
      ⟨.bCopyRetW b isTail j, Tape.mk' (ListBlank.append (W₁.map some).reverse (L.cons none))
        (ListBlank.mk (none :: W₂.map some ++ [none] ++ (out0 ++ [b]).map some))⟩
      ⟨.bCopyAdvance isTail j, Tape.mk' (ListBlank.append (W₁.map some).reverse (L.cons none))
        (ListBlank.mk (some b :: W₂.map some ++ [none] ++ (out0 ++ [b]).map some))⟩ := by
    apply ReachesIn.single
    have hw : (Tape.mk' (ListBlank.append (W₁.map some).reverse (L.cons none))
          (ListBlank.mk (none :: W₂.map some ++ [none] ++ (out0 ++ [b]).map some))).write (some b) =
        Tape.mk' (ListBlank.append (W₁.map some).reverse (L.cons none))
          (ListBlank.mk (some b :: W₂.map some ++ [none] ++ (out0 ++ [b]).map some)) := by
      simp [Tape.write_mk']
    rw [← hw]
    exact step_write (by simp [machB, Tape.mk'])
  have h10 : ReachesIn machB 1
      ⟨.bCopyAdvance isTail j, Tape.mk' (ListBlank.append (W₁.map some).reverse (L.cons none))
        (ListBlank.mk (some b :: W₂.map some ++ [none] ++ (out0 ++ [b]).map some))⟩
      ⟨.bSkipFalse 0 isTail j, Tape.mk'
        (ListBlank.append ((W₁ ++ [b]).map some).reverse (L.cons none))
        (ListBlank.mk (W₂.map some ++ [none] ++ (out0 ++ [b]).map some))⟩ := by
    apply ReachesIn.single
    have hm : (Tape.mk' (ListBlank.append (W₁.map some).reverse (L.cons none))
          (ListBlank.mk (some b :: W₂.map some ++ [none] ++ (out0 ++ [b]).map some))).move .right =
        Tape.mk' (ListBlank.append ((W₁ ++ [b]).map some).reverse (L.cons none))
          (ListBlank.mk (W₂.map some ++ [none] ++ (out0 ++ [b]).map some)) := by
      simp [Tape.move_right_mk', List.map_append, ListBlank.append]
    rw [← hm]
    exact step_move (by simp [machB])
  have htot := ((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10
  have hlen : 1 + W₂.length + 1 + out0.length + 1 + (out0.length + 1) + 1 + W₂.length + 1 + 1 =
      2 * W₂.length + 2 * out0.length + 7 := by omega
  rwa [hlen] at htot

private theorem bCopyOnes_loop (k : ℕ) (j : Fin 18) :
    ∀ (W₁ W₂ out0 : Word) (L : ListBlank Sym),
      ∃ t ≤ (k + 1) * (2 * (W₁.length + k + 1 + W₂.length) + 2 * (out0.length + k) + 10),
        ReachesIn machB t
          ⟨.bSkipFalse 0 false j, Tape.mk'
            (ListBlank.append (W₁.map some).reverse (L.cons none))
            (ListBlank.mk ((List.replicate k true ++ false :: W₂).map some ++ [none] ++ out0.map some))⟩
          ⟨.bDispatch j.succ, Tape.mk' L
            (ListBlank.mk (none :: (W₁ ++ List.replicate k true ++ false :: W₂).map some ++
              [none] ++ (out0 ++ List.replicate k true).map some))⟩ := by
  induction k with
  | zero =>
    intro W₁ W₂ out0 L
    simp only [List.replicate_zero, List.nil_append, List.append_nil, List.map_cons]
    have h1 : ReachesIn machB 1
        ⟨.bSkipFalse 0 false j, Tape.mk'
          (ListBlank.append (W₁.map some).reverse (L.cons none))
          (ListBlank.mk (some false :: W₂.map some ++ [none] ++ out0.map some))⟩
        ⟨.bConstRetW j, (Tape.mk'
          (ListBlank.append (W₁.map some).reverse (L.cons none))
          (ListBlank.mk (some false :: W₂.map some ++ [none] ++ out0.map some))).move .left⟩ := by
      apply ReachesIn.single
      exact step_move (by simp [machB, Tape.mk'])
    have h2 := reaches_scanLeft machB (.bConstRetW j) (W₁.map some).reverse (L.cons none)
      (ListBlank.mk (some false :: W₂.map some ++ [none] ++ out0.map some))
      (by intro x hx; rw [List.mem_reverse] at hx; rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; rfl)
    simp only [List.reverse_reverse, ListBlank.append_mk, List.length_reverse, List.length_map] at h2
    have h2_end : (Tape.mk' (L.cons none)
          (ListBlank.mk (W₁.map some ++ (some false :: W₂.map some ++ [none] ++ out0.map some)))).move .left =
        Tape.mk' L (ListBlank.mk (none :: (W₁ ++ false :: W₂).map some ++ [none] ++ out0.map some)) := by
      simp [Tape.move_left_mk', List.map_append, List.append_assoc]
    rw [h2_end] at h2
    have h3 : ReachesIn machB 1
        ⟨.bConstRetW j, Tape.mk' L
          (ListBlank.mk (none :: (W₁ ++ false :: W₂).map some ++ [none] ++ out0.map some))⟩
        ⟨.bDispatch j.succ, Tape.mk' L
          (ListBlank.mk (none :: (W₁ ++ false :: W₂).map some ++ [none] ++ out0.map some))⟩ := by
      apply ReachesIn.single
      have hw : (Tape.mk' L
            (ListBlank.mk (none :: (W₁ ++ false :: W₂).map some ++ [none] ++ out0.map some))).write none =
          Tape.mk' L (ListBlank.mk (none :: (W₁ ++ false :: W₂).map some ++ [none] ++ out0.map some)) := by
        simp [Tape.write_mk']
      rw [← hw]
      exact step_write (by simp [machB, Tape.mk'])
    refine ⟨_, ?_, (h1.trans h2).trans h3⟩
    omega
  | succ k ih =>
    intro W₁ W₂ out0 L
    have h1 : ReachesIn machB 1
        ⟨.bSkipFalse 0 false j, Tape.mk'
          (ListBlank.append (W₁.map some).reverse (L.cons none))
          (ListBlank.mk (some true :: (List.replicate k true ++ false :: W₂).map some ++ [none] ++ out0.map some))⟩
        ⟨.bCopyStep true false j, Tape.mk'
          (ListBlank.append (W₁.map some).reverse (L.cons none))
          (ListBlank.mk (none :: (List.replicate k true ++ false :: W₂).map some ++ [none] ++ out0.map some))⟩ := by
      apply ReachesIn.single
      have hw : (Tape.mk' (ListBlank.append (W₁.map some).reverse (L.cons none))
            (ListBlank.mk (some true :: (List.replicate k true ++ false :: W₂).map some ++ [none] ++ out0.map some))).write none =
          Tape.mk' (ListBlank.append (W₁.map some).reverse (L.cons none))
            (ListBlank.mk (none :: (List.replicate k true ++ false :: W₂).map some ++ [none] ++ out0.map some)) := by
        simp [Tape.write_mk']
      rw [← hw]
      exact step_write (by simp [machB, Tape.mk'])
    have h2 := bCopyOneBit true false j W₁ (List.replicate k true ++ false :: W₂) out0 L
    rcases ih (W₁ ++ [true]) W₂ (out0 ++ [true]) L with ⟨trest, htrest, hrest⟩
    have hstart : (List.replicate (k + 1) true ++ false :: W₂).map some ++ [none] ++ out0.map some =
        some true :: (List.replicate k true ++ false :: W₂).map some ++ [none] ++ out0.map some := by
      simp [List.replicate_succ]
    rw [hstart]
    have hend1 : (W₁ ++ [true]) ++ List.replicate k true ++ false :: W₂ =
        W₁ ++ List.replicate (k + 1) true ++ false :: W₂ := by
      simp [List.replicate_succ, List.append_assoc]
    have hend2 : (out0 ++ [true]) ++ List.replicate k true = out0 ++ List.replicate (k + 1) true := by
      simp [List.replicate_succ, List.append_assoc]
    rw [hend1, hend2] at hrest
    refine ⟨_, ?_, (h1.trans h2).trans hrest⟩
    simp only [List.length_append, List.length_replicate,
      List.length_cons, List.length_nil] at htrest ⊢
    have hle1 : 1 + (2 * (k + (W₂.length + 1)) + 2 * out0.length + 7) ≤
        2 * (W₁.length + (k + 1) + 1 + W₂.length) + 2 * (out0.length + (k + 1)) + 10 := by omega
    have hle2 : 2 * (W₁.length + 1 + k + 1 + W₂.length) + 2 * (out0.length + 1 + k) + 10 =
        2 * (W₁.length + (k + 1) + 1 + W₂.length) + 2 * (out0.length + (k + 1)) + 10 := by omega
    nlinarith

private theorem bCopyTail_loop (G : Word) (j : Fin 18) :
    ∀ (W₁ out0 : Word) (L : ListBlank Sym),
      ∃ t ≤ (G.length + 1) * (2 * (W₁.length + G.length) + 2 * (out0.length + G.length) + 10),
        ReachesIn machB t
          ⟨.bSkipFalse 0 true j, Tape.mk'
            (ListBlank.append (W₁.map some).reverse (L.cons none))
            (ListBlank.mk (G.map some ++ [none] ++ out0.map some))⟩
          ⟨.bDispatch j.succ, Tape.mk' L
            (ListBlank.mk (none :: (W₁ ++ G).map some ++ [none] ++ (out0 ++ G).map some))⟩ := by
  induction G with
  | nil =>
    intro W₁ out0 L
    simp only [List.map_nil, List.nil_append, List.append_nil, List.singleton_append]
    have h1 : ReachesIn machB 1
        ⟨.bSkipFalse 0 true j, Tape.mk'
          (ListBlank.append (W₁.map some).reverse (L.cons none))
          (ListBlank.mk (none :: out0.map some))⟩
        ⟨.bConstRetW j, (Tape.mk'
          (ListBlank.append (W₁.map some).reverse (L.cons none))
          (ListBlank.mk (none :: out0.map some))).move .left⟩ := by
      apply ReachesIn.single
      exact step_move (by simp [machB, Tape.mk'])
    have h2 := reaches_scanLeft machB (.bConstRetW j) (W₁.map some).reverse (L.cons none)
      (ListBlank.mk (none :: out0.map some))
      (by intro x hx; rw [List.mem_reverse] at hx; rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; rfl)
    simp only [List.reverse_reverse, ListBlank.append_mk, List.length_reverse, List.length_map] at h2
    have h2_end : (Tape.mk' (L.cons none)
          (ListBlank.mk (W₁.map some ++ (none :: out0.map some)))).move .left =
        Tape.mk' L (ListBlank.mk (none :: W₁.map some ++ [none] ++ out0.map some)) := by
      simp [Tape.move_left_mk', List.append_assoc]
    rw [h2_end] at h2
    have h3 : ReachesIn machB 1
        ⟨.bConstRetW j, Tape.mk' L
          (ListBlank.mk (none :: W₁.map some ++ [none] ++ out0.map some))⟩
        ⟨.bDispatch j.succ, Tape.mk' L
          (ListBlank.mk (none :: W₁.map some ++ [none] ++ out0.map some))⟩ := by
      apply ReachesIn.single
      have hw : (Tape.mk' L (ListBlank.mk (none :: W₁.map some ++ [none] ++ out0.map some))).write none =
          Tape.mk' L (ListBlank.mk (none :: W₁.map some ++ [none] ++ out0.map some)) := by
        simp [Tape.write_mk']
      rw [← hw]
      exact step_write (by simp [machB, Tape.mk'])
    refine ⟨_, ?_, (h1.trans h2).trans h3⟩
    simp only [List.length_nil]
    omega
  | cons b G' ih =>
    intro W₁ out0 L
    have h1 : ReachesIn machB 1
        ⟨.bSkipFalse 0 true j, Tape.mk'
          (ListBlank.append (W₁.map some).reverse (L.cons none))
          (ListBlank.mk (some b :: G'.map some ++ [none] ++ out0.map some))⟩
        ⟨.bCopyStep b true j, Tape.mk'
          (ListBlank.append (W₁.map some).reverse (L.cons none))
          (ListBlank.mk (none :: G'.map some ++ [none] ++ out0.map some))⟩ := by
      apply ReachesIn.single
      have hw : (Tape.mk' (ListBlank.append (W₁.map some).reverse (L.cons none))
            (ListBlank.mk (some b :: G'.map some ++ [none] ++ out0.map some))).write none =
          Tape.mk' (ListBlank.append (W₁.map some).reverse (L.cons none))
            (ListBlank.mk (none :: G'.map some ++ [none] ++ out0.map some)) := by
        simp [Tape.write_mk']
      rw [← hw]
      exact step_write (by simp [machB, Tape.mk'])
    have h2 := bCopyOneBit b true j W₁ G' out0 L
    rcases ih (W₁ ++ [b]) (out0 ++ [b]) L with ⟨trest, htrest, hrest⟩
    have hend1 : (W₁ ++ [b]) ++ G' = W₁ ++ (b :: G') := by simp [List.append_assoc]
    have hend2 : (out0 ++ [b]) ++ G' = out0 ++ (b :: G') := by simp [List.append_assoc]
    rw [hend1, hend2] at hrest
    refine ⟨_, ?_, (h1.trans h2).trans hrest⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at htrest ⊢
    have hle1 : 1 + (2 * G'.length + 2 * out0.length + 7) ≤
        2 * (W₁.length + (G'.length + 1)) + 2 * (out0.length + (G'.length + 1)) + 10 := by omega
    have hle2 : 2 * (W₁.length + 1 + G'.length) + 2 * (out0.length + 1 + G'.length) + 10 =
        2 * (W₁.length + (G'.length + 1)) + 2 * (out0.length + (G'.length + 1)) + 10 := by omega
    nlinarith

private theorem bSkipField (r : ℕ) (hr : r + 1 < 5) (isTail : Bool) (j : Fin 18)
    (k : ℕ) (W₁ rest : Word) (L : ListBlank Sym) :
    ReachesIn machB (k + 1)
      ⟨.bSkipFalse ⟨r + 1, hr⟩ isTail j, Tape.mk'
        (ListBlank.append (W₁.map some).reverse L)
        (ListBlank.mk ((field k ++ rest).map some))⟩
      ⟨.bSkipFalse ⟨r, Nat.lt_of_succ_lt hr⟩ isTail j, Tape.mk'
        (ListBlank.append ((W₁ ++ field k).map some).reverse L)
        (ListBlank.mk (rest.map some))⟩ := by
  have h1 := reaches_scanRight machB (.bSkipFalse ⟨r + 1, hr⟩ isTail j)
    ((List.replicate k true).map some)
    (ListBlank.append (W₁.map some).reverse L)
    (ListBlank.mk (some false :: rest.map some))
    (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      rw [List.mem_replicate] at hc
      rw [hc.2]
      rfl)
  simp only [ListBlank.append_mk, List.length_map, List.length_replicate] at h1
  have hstart : (field k ++ rest).map some =
      (List.replicate k true).map some ++ (some false :: rest.map some) := by
    simp [field, List.map_append, List.append_assoc]
  rw [hstart]
  have h2 : ReachesIn machB 1
      ⟨.bSkipFalse ⟨r + 1, hr⟩ isTail j, Tape.mk'
        (ListBlank.append ((List.replicate k true).map some).reverse
          (ListBlank.append (W₁.map some).reverse L))
        (ListBlank.mk (some false :: rest.map some))⟩
      ⟨.bSkipFalse ⟨r, Nat.lt_of_succ_lt hr⟩ isTail j, Tape.mk'
        (ListBlank.append ((W₁ ++ field k).map some).reverse L)
        (ListBlank.mk (rest.map some))⟩ := by
    apply ReachesIn.single
    have hm : (Tape.mk'
          (ListBlank.append ((List.replicate k true).map some).reverse
            (ListBlank.append (W₁.map some).reverse L))
          (ListBlank.mk (some false :: rest.map some))).move .right =
        Tape.mk' (ListBlank.append ((W₁ ++ field k).map some).reverse L)
          (ListBlank.mk (rest.map some)) := by
      simp only [Tape.move_right_mk', field, List.map_append, List.reverse_append,
        ListBlank.append_assoc]
      rfl
    rw [← hm]
    exact step_move (by simp [machB, Tape.mk'])
  exact h1.trans h2

private theorem bSkipField_withSep (r : ℕ) (hr : r + 1 < 5) (isTail : Bool) (j : Fin 18)
    (k : ℕ) (W₁ rest out0 : Word) (L : ListBlank Sym) :
    ReachesIn machB (k + 1)
      ⟨.bSkipFalse ⟨r + 1, hr⟩ isTail j, Tape.mk'
        (ListBlank.append (W₁.map some).reverse (L.cons none))
        (ListBlank.mk ((field k ++ rest).map some ++ [none] ++ out0.map some))⟩
      ⟨.bSkipFalse ⟨r, Nat.lt_of_succ_lt hr⟩ isTail j, Tape.mk'
        (ListBlank.append ((W₁ ++ field k).map some).reverse (L.cons none))
        (ListBlank.mk (rest.map some ++ [none] ++ out0.map some))⟩ := by
  have h1 := reaches_scanRight machB (.bSkipFalse ⟨r + 1, hr⟩ isTail j)
    ((List.replicate k true).map some)
    (ListBlank.append (W₁.map some).reverse (L.cons none))
    (ListBlank.mk (some false :: rest.map some ++ [none] ++ out0.map some))
    (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      rw [List.mem_replicate] at hc
      rw [hc.2]
      rfl)
  simp only [ListBlank.append_mk, List.length_map, List.length_replicate] at h1
  have hstart : (field k ++ rest).map some ++ [none] ++ out0.map some =
      (List.replicate k true).map some ++ (some false :: rest.map some ++ [none] ++ out0.map some) := by
    simp [field, List.map_append, List.append_assoc]
  rw [hstart]
  have h2 : ReachesIn machB 1
      ⟨.bSkipFalse ⟨r + 1, hr⟩ isTail j, Tape.mk'
        (ListBlank.append ((List.replicate k true).map some).reverse
          (ListBlank.append (W₁.map some).reverse (L.cons none)))
        (ListBlank.mk (some false :: rest.map some ++ [none] ++ out0.map some))⟩
      ⟨.bSkipFalse ⟨r, Nat.lt_of_succ_lt hr⟩ isTail j, Tape.mk'
        (ListBlank.append ((W₁ ++ field k).map some).reverse (L.cons none))
        (ListBlank.mk (rest.map some ++ [none] ++ out0.map some))⟩ := by
    apply ReachesIn.single
    have hm : (Tape.mk'
          (ListBlank.append ((List.replicate k true).map some).reverse
            (ListBlank.append (W₁.map some).reverse (L.cons none)))
          (ListBlank.mk (some false :: rest.map some ++ [none] ++ out0.map some))).move .right =
        Tape.mk' (ListBlank.append ((W₁ ++ field k).map some).reverse (L.cons none))
          (ListBlank.mk (rest.map some ++ [none] ++ out0.map some)) := by
      simp only [Tape.move_right_mk', field, List.map_append, List.reverse_append,
        ListBlank.append_assoc]
      rfl
    rw [← hm]
    exact step_move (by simp [machB, Tape.mk'])
  exact h1.trans h2

private theorem bRunOp (n k_anc q m : ℕ) (G out0 : Word) (L : ListBlank Sym) (j : Fin 18) :
    let W := field n ++ field k_anc ++ field q ++ field m ++ G
    ∃ t ≤ (W.length + 1) * (4 * W.length + 2 * out0.length + 15),
      ReachesIn machB t
        ⟨.bDispatch j.castSucc, Tape.mk' L (ListBlank.mk (none :: W.map some ++ [none] ++ out0.map some))⟩
        ⟨.bDispatch j.succ, Tape.mk' L
          (ListBlank.mk (none :: W.map some ++ [none] ++ (out0 ++ opOut n k_anc q m G (progB j)).map some))⟩ := by
  intro W
  have hW_len : W.length = (n + 1) + (k_anc + 1) + (q + 1) + (m + 1) + G.length := by
    simp [W, field]; omega
  cases hop : progB j with
  | constBit b =>
    have h0 : ReachesIn machB 1
        ⟨.bDispatch j.castSucc, Tape.mk' L (ListBlank.mk (none :: W.map some ++ [none] ++ out0.map some))⟩
        ⟨.bConstScanW b j, Tape.mk' (L.cons none) (ListBlank.mk (W.map some ++ [none] ++ out0.map some))⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk' L (ListBlank.mk (none :: W.map some ++ [none] ++ out0.map some))).move .right =
          Tape.mk' (L.cons none) (ListBlank.mk (W.map some ++ [none] ++ out0.map some)) := by
        simp [Tape.move_right_mk']
      rw [← hm]
      exact step_move (by simp [machB, hop])
    have h1 := bConst_run b j W out0 L
    refine ⟨_, ?_, h0.trans h1⟩
    nlinarith
  | fieldOnes idx =>
    have h0 : ReachesIn machB 1
        ⟨.bDispatch j.castSucc, Tape.mk' L (ListBlank.mk (none :: W.map some ++ [none] ++ out0.map some))⟩
        ⟨.bSkipFalse ⟨idx.val, by omega⟩ false j, Tape.mk'
          (ListBlank.append (([] : Word).map some).reverse (L.cons none))
          (ListBlank.mk (W.map some ++ [none] ++ out0.map some))⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk' L (ListBlank.mk (none :: W.map some ++ [none] ++ out0.map some))).move .right =
          Tape.mk' (ListBlank.append (([] : Word).map some).reverse (L.cons none))
            (ListBlank.mk (W.map some ++ [none] ++ out0.map some)) := by
        simp [Tape.move_right_mk', ListBlank.append]
      rw [← hm]
      exact step_move (by simp [machB, hop])
    fin_cases idx
    · -- idx = 0
      rcases bCopyOnes_loop n j [] (field k_anc ++ field q ++ field m ++ G) out0 L with ⟨tc, htc, hc⟩
      have hW_eq : W = List.replicate n true ++ false :: (field k_anc ++ field q ++ field m ++ G) := by
        simp [W, field, List.append_assoc]
      have hW_eq2 : [] ++ List.replicate n true ++ false :: (field k_anc ++ field q ++ field m ++ G) = W := by
        simpa using hW_eq.symm
      rw [← hW_eq, hW_eq2] at hc
      refine ⟨_, ?_, h0.trans hc⟩
      simp only [List.length_nil, List.length_append, field, List.length_replicate,
        List.length_singleton] at htc ⊢
      nlinarith
    · -- idx = 1
      have hW1 : W = field n ++ (field k_anc ++ field q ++ field m ++ G) := by
        simp [W, List.append_assoc]
      have hs1 := bSkipField_withSep 0 (by omega) false j n [] (field k_anc ++ field q ++ field m ++ G) out0 L
      rw [← hW1] at hs1
      rcases bCopyOnes_loop k_anc j ([] ++ field n) (field q ++ field m ++ G) out0 L with ⟨tc, htc, hc⟩
      have hr1 : field k_anc ++ field q ++ field m ++ G =
          List.replicate k_anc true ++ false :: (field q ++ field m ++ G) := by
        simp [field, List.append_assoc]
      have hW_eq2 : ([] ++ field n) ++ List.replicate k_anc true ++ false :: (field q ++ field m ++ G) = W := by
        simp [W, field, List.append_assoc]
      rw [← hr1, hW_eq2] at hc
      refine ⟨_, ?_, (h0.trans hs1).trans hc⟩
      simp only [List.length_nil, List.length_append, field, List.length_replicate,
        List.length_singleton] at htc ⊢
      nlinarith
    · -- idx = 2
      have hW1 : W = field n ++ (field k_anc ++ (field q ++ field m ++ G)) := by
        simp [W, List.append_assoc]
      have hs1 := bSkipField_withSep 1 (by omega) false j n [] (field k_anc ++ (field q ++ field m ++ G)) out0 L
      rw [← hW1] at hs1
      have hs2 := bSkipField_withSep 0 (by omega) false j k_anc ([] ++ field n) (field q ++ field m ++ G) out0 L
      rcases bCopyOnes_loop q j (([] ++ field n) ++ field k_anc) (field m ++ G) out0 L with ⟨tc, htc, hc⟩
      have hr2 : field q ++ field m ++ G = List.replicate q true ++ false :: (field m ++ G) := by
        simp [field, List.append_assoc]
      have hW_eq2 : (([] ++ field n) ++ field k_anc) ++ List.replicate q true ++ false :: (field m ++ G) = W := by
        simp [W, field, List.append_assoc]
      rw [← hr2, hW_eq2] at hc
      refine ⟨_, ?_, ((h0.trans hs1).trans hs2).trans hc⟩
      simp only [List.length_nil, List.length_append, field, List.length_replicate,
        List.length_singleton] at htc ⊢
      nlinarith
    · -- idx = 3
      have hW1 : W = field n ++ (field k_anc ++ (field q ++ (field m ++ G))) := by
        simp [W, List.append_assoc]
      have hs1 := bSkipField_withSep 2 (by omega) false j n [] (field k_anc ++ (field q ++ (field m ++ G))) out0 L
      rw [← hW1] at hs1
      have hs2 := bSkipField_withSep 1 (by omega) false j k_anc ([] ++ field n) (field q ++ (field m ++ G)) out0 L
      have hs3 := bSkipField_withSep 0 (by omega) false j q (([] ++ field n) ++ field k_anc) (field m ++ G) out0 L
      rcases bCopyOnes_loop m j ((([] ++ field n) ++ field k_anc) ++ field q) G out0 L with ⟨tc, htc, hc⟩
      have hr3 : field m ++ G = List.replicate m true ++ false :: G := by
        simp [field, List.append_assoc]
      have hW_eq2 : ((([] ++ field n) ++ field k_anc) ++ field q) ++ List.replicate m true ++ false :: G = W := by
        simp [W, field, List.append_assoc]
      rw [← hr3, hW_eq2] at hc
      refine ⟨_, ?_, (((h0.trans hs1).trans hs2).trans hs3).trans hc⟩
      simp only [List.length_nil, List.length_append, field, List.length_replicate,
        List.length_singleton] at htc ⊢
      nlinarith
  | tailG =>
    have h0 : ReachesIn machB 1
        ⟨.bDispatch j.castSucc, Tape.mk' L (ListBlank.mk (none :: W.map some ++ [none] ++ out0.map some))⟩
        ⟨.bSkipFalse ⟨4, by omega⟩ true j, Tape.mk'
          (ListBlank.append (([] : Word).map some).reverse (L.cons none))
          (ListBlank.mk (W.map some ++ [none] ++ out0.map some))⟩ := by
      apply ReachesIn.single
      have hm : (Tape.mk' L (ListBlank.mk (none :: W.map some ++ [none] ++ out0.map some))).move .right =
          Tape.mk' (ListBlank.append (([] : Word).map some).reverse (L.cons none))
            (ListBlank.mk (W.map some ++ [none] ++ out0.map some)) := by
        simp [Tape.move_right_mk', ListBlank.append]
      rw [← hm]
      exact step_move (by simp [machB, hop])
    have hW1 : W = field n ++ (field k_anc ++ (field q ++ (field m ++ G))) := by
      simp [W, List.append_assoc]
    have hs1 := bSkipField_withSep 3 (by omega) true j n [] (field k_anc ++ (field q ++ (field m ++ G))) out0 L
    rw [← hW1] at hs1
    have hs2 := bSkipField_withSep 2 (by omega) true j k_anc ([] ++ field n) (field q ++ (field m ++ G)) out0 L
    have hs3 := bSkipField_withSep 1 (by omega) true j q (([] ++ field n) ++ field k_anc) (field m ++ G) out0 L
    have hs4 := bSkipField_withSep 0 (by omega) true j m ((([] ++ field n) ++ field k_anc) ++ field q) G out0 L
    rcases bCopyTail_loop G j (((([] ++ field n) ++ field k_anc) ++ field q) ++ field m) out0 L with ⟨tc, htc, hc⟩
    have hW_eq2 : (((([] ++ field n) ++ field k_anc) ++ field q) ++ field m) ++ G = W := by
      simp [W, List.append_assoc]
    rw [hW_eq2] at hc
    refine ⟨_, ?_, ((((h0.trans hs1).trans hs2).trans hs3).trans hs4).trans hc⟩
    simp only [List.length_nil, List.length_append, field, List.length_replicate,
      List.length_singleton] at htc ⊢
    nlinarith

private def opsPrefix (n k_anc q m : ℕ) (G : Word) : ℕ → Word
  | 0 => []
  | r + 1 =>
    if h : r < 18 then opsPrefix n k_anc q m G r ++ opOut n k_anc q m G (progB ⟨r, h⟩)
    else opsPrefix n k_anc q m G r

private theorem opsPrefix_len_le (n k_anc q m : ℕ) (G : Word) (r : ℕ) :
    let W := field n ++ field k_anc ++ field q ++ field m ++ G
    (opsPrefix n k_anc q m G r).length ≤ r * W.length := by
  intro W
  have hW : W.length = (n + 1) + (k_anc + 1) + (q + 1) + (m + 1) + G.length := by
    simp [W, field]; omega
  induction r with
  | zero => simp [opsPrefix]
  | succ r ih =>
    simp only [opsPrefix]
    split_ifs with hr
    · have hop : (opOut n k_anc q m G (progB ⟨r, hr⟩)).length ≤ W.length := by
        cases h : progB ⟨r, hr⟩ with
        | constBit b => simp [opOut]; omega
        | fieldOnes idx =>
          fin_cases idx <;> (simp only [opOut, List.length_replicate]; omega)
        | tailG => simp [opOut]; omega
      rw [List.length_append]
      have : (r + 1) * W.length = r * W.length + W.length := by ring
      omega
    · have : r * W.length ≤ (r + 1) * W.length := Nat.mul_le_mul_right _ (Nat.le_succ r)
      omega

private theorem opsPrefix_18 (n k_anc q m : ℕ) (G : Word) :
    opsPrefix n k_anc q m G 18 =
      field (k_anc + 1) ++ field (n + k_anc) ++ field (m + 1) ++ G ++
      [false] ++ field q ++ field q ++ field (n + k_anc) := by
  have hrep : ∀ a b : ℕ, List.replicate a true ++ List.replicate b true = List.replicate (a + b) true :=
    fun a b => (List.replicate_add a b true).symm
  have h0 : (0 : Fin 4).val = 0 := rfl
  have h1 : (1 : Fin 4).val = 1 := rfl
  have h2 : (2 : Fin 4).val = 2 := rfl
  simp only [opsPrefix, progB, opOut, field, h0, h1, h2, List.replicate_succ, List.nil_append,
    List.cons_append, List.append_assoc,
    show 0 < 18 by omega, show 1 < 18 by omega, show 2 < 18 by omega, show 3 < 18 by omega,
    show 4 < 18 by omega, show 5 < 18 by omega, show 6 < 18 by omega, show 7 < 18 by omega,
    show 8 < 18 by omega, show 9 < 18 by omega, show 10 < 18 by omega, show 11 < 18 by omega,
    show 12 < 18 by omega, show 13 < 18 by omega, show 14 < 18 by omega, show 15 < 18 by omega,
    show 16 < 18 by omega, show 17 < 18 by omega, ↓reduceDIte]
  simp only [← List.append_assoc, hrep]

private theorem bRunPrefix (n k_anc q m : ℕ) (G : Word) (L : ListBlank Sym) :
    ∀ (r : ℕ) (hr : r ≤ 18),
      let W := field n ++ field k_anc ++ field q ++ field m ++ G
      ∃ t ≤ r * ((W.length + 1) * (40 * W.length + 15)),
        ReachesIn machB t
          ⟨.bDispatch 0, Tape.mk' L (ListBlank.mk (none :: W.map some ++ [none] ++ ([] : Word).map some))⟩
          ⟨.bDispatch ⟨r, by omega⟩, Tape.mk' L
            (ListBlank.mk (none :: W.map some ++ [none] ++ (opsPrefix n k_anc q m G r).map some))⟩ := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨0, by simp, by simpa [opsPrefix] using ReachesIn.refl machB _⟩
  | succ r ih =>
    intro hr W
    rcases ih (by omega) with ⟨t1, ht1, h1⟩
    let j : Fin 18 := ⟨r, by omega⟩
    rcases bRunOp n k_anc q m G (opsPrefix n k_anc q m G r) L j with ⟨t2, ht2, h2⟩
    have hlen_pre := opsPrefix_len_le n k_anc q m G r
    have hnext : opsPrefix n k_anc q m G (r + 1) =
        opsPrefix n k_anc q m G r ++ opOut n k_anc q m G (progB j) := by
      simp [opsPrefix, j, show r < 18 by omega]
    have hcast : j.castSucc = ⟨r, by omega⟩ := rfl
    have hsucc : j.succ = ⟨r + 1, by omega⟩ := rfl
    rw [hcast, hsucc, ← hnext] at h2
    refine ⟨t1 + t2, ?_, h1.trans h2⟩
    have hstep : 4 * W.length + 2 * (opsPrefix n k_anc q m G r).length + 15 ≤ 40 * W.length + 15 := by
      dsimp only [W] at hlen_pre ⊢
      have : r * (field n ++ field k_anc ++ field q ++ field m ++ G).length ≤
          18 * (field n ++ field k_anc ++ field q ++ field m ++ G).length :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have h2' : t2 ≤ (W.length + 1) * (40 * W.length + 15) :=
      le_trans ht2 (Nat.mul_le_mul_left _ hstep)
    have hmul : (r + 1) * ((W.length + 1) * (40 * W.length + 15)) =
        r * ((W.length + 1) * (40 * W.length + 15)) + (W.length + 1) * (40 * W.length + 15) := by
      ring
    dsimp only [W] at ht1 h2' hmul ⊢
    omega

private theorem stageB_run (n k_anc q m : ℕ) (G : Word) (L : ListBlank Sym) :
    let W := field n ++ field k_anc ++ field q ++ field m ++ G
    let out' := field (k_anc + 1) ++ field (n + k_anc) ++ field (m + 1) ++ G ++
      [false] ++ field q ++ field q ++ field (n + k_anc)
    ∃ t ≤ 1000 * (W.length + 1) ^ 2,
      ∃ zB : TM0.Cfg Sym StateB,
        ReachesIn machB t ⟨.bInit, Tape.mk' L (ListBlank.mk (W.map some))⟩ zB ∧
        TM0.step machB zB = none ∧
        zB.Tape.right₀ = ListBlank.mk (out'.map some) := by
  intro W out'
  have hW_ne : W ≠ [] := by
    simp [W, field]
  rcases List.exists_cons_of_ne_nil hW_ne with ⟨b0, rest, hW_cons⟩
  have hshift := bShift_init b0 rest L
  dsimp only at hshift
  rw [← hW_cons] at hshift
  have hpad : ListBlank.mk (none :: W.map some) =
      ListBlank.mk (none :: W.map some ++ [none] ++ ([] : Word).map some) := by
    simp only [List.map_nil, List.append_nil]
    exact Quotient.sound' (Or.inl ⟨1, by simp⟩)
  rw [hpad] at hshift
  rcases bRunPrefix n k_anc q m G L 18 (le_refl 18) with ⟨trun, htrun, hrun⟩
  rw [opsPrefix_18] at hrun
  have hfin1 : ReachesIn machB 1
      ⟨.bDispatch ⟨18, by omega⟩, Tape.mk' L (ListBlank.mk (none :: W.map some ++ [none] ++ out'.map some))⟩
      ⟨.bFinishScan, Tape.mk' (L.cons none) (ListBlank.mk (W.map some ++ (none :: out'.map some)))⟩ := by
    apply ReachesIn.single
    have hm : (Tape.mk' L (ListBlank.mk (none :: W.map some ++ [none] ++ out'.map some))).move .right =
        Tape.mk' (L.cons none) (ListBlank.mk (W.map some ++ (none :: out'.map some))) := by
      simp [Tape.move_right_mk', List.append_assoc]
    rw [← hm]
    have hlast : (⟨18, by omega⟩ : Fin 19) = Fin.last 18 := rfl
    rw [hlast]
    exact step_move (by rw [machB, Fin.lastCases_last])
  have hfin2 := reaches_scanRight machB .bFinishScan (W.map some) (L.cons none)
    (ListBlank.mk (none :: out'.map some))
    (by intro x hx; rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; rfl)
  simp only [ListBlank.append_mk, List.length_map] at hfin2
  have hfin3 : ReachesIn machB 1
      ⟨.bFinishScan, Tape.mk' (ListBlank.append (W.map some).reverse (L.cons none))
        (ListBlank.mk (none :: out'.map some))⟩
      ⟨.bHalt, Tape.mk' ((ListBlank.append (W.map some).reverse (L.cons none)).cons none)
        (ListBlank.mk (out'.map some))⟩ := by
    apply ReachesIn.single
    have hm : (Tape.mk' (ListBlank.append (W.map some).reverse (L.cons none))
          (ListBlank.mk (none :: out'.map some))).move .right =
        Tape.mk' ((ListBlank.append (W.map some).reverse (L.cons none)).cons none)
          (ListBlank.mk (out'.map some)) := by
      simp [Tape.move_right_mk']
    rw [← hm]
    exact step_move (by simp [machB, Tape.mk'])
  have htot := (((hshift.trans hrun).trans hfin1).trans hfin2).trans hfin3
  refine ⟨_, ?_, ⟨.bHalt, Tape.mk' ((ListBlank.append (W.map some).reverse (L.cons none)).cons none)
      (ListBlank.mk (out'.map some))⟩, htot, rfl, Tape.mk'_right₀ _ _⟩
  nlinarith

/-! ### Part 5: Combining Stage A and Stage B for Uniform (fun n => negProg (F n)) -/

private theorem negProg_uniform (F : ∀ n, Program Nand n)
    (hUnif : Uniform F Nand.code) :
    Uniform (fun n => negProg (F n)) Nand.code := by
  rcases hUnif with ⟨s, M, c, k, hrun⟩
  let Mcomb : TM0.Machine Sym (SeqState (StateA s) StateB) := seqMachine (machA M) machB
  let Ctot := 10000 * (c + 3) ^ 2
  let Ktot := 2 * (k + 1)
  apply polyTransduces_of_finite_machine Mcomb
    (fun n => List.replicate n true)
    (fun n => (negProg (F n)).code Nand.code)
    Ctot Ktot
  intro n
  rcases hrun n with ⟨z, ⟨⟨⟨steps, heval⟩, hle⟩⟩, hhalt, hright⟩
  simp only [List.length_replicate] at hle
  rcases stageA_run M n steps ((F n).code Nand.code) z heval hhalt hright with
    ⟨hout_len, tA, htA, zA, hreachA, hhaltA, hrightA⟩
  have hW_eq : field n ++ (F n).code Nand.code =
      field n ++ field (F n).ancillas ++ field (F n).output.val ++
      field (F n).gates.length ++ (F n).gates.flatMap Nand.code := by
    simp [Program.code, List.append_assoc]
  have hA_tape : zA.Tape = Tape.mk' zA.Tape.left (ListBlank.mk ((field n ++ (F n).code Nand.code).map some)) := by
    rw [← hrightA, Tape.mk'_left_right₀]
  rcases stageB_run n (F n).ancillas (F n).output.val (F n).gates.length
      ((F n).gates.flatMap Nand.code) zA.Tape.left with
    ⟨tB, htB, zB, hreachB, hhaltB, hrightB⟩
  have h1 := seqMachine_left (machA M) machB tA _ zA hreachA
  have hbridge : ReachesIn Mcomb 1 ⟨.inl zA.q, zA.Tape⟩ ⟨.inr .bInit, zA.Tape⟩ := by
    apply ReachesIn.single
    have hAnone : machA M zA.q zA.Tape.head = none := by
      simp only [TM0.step, Option.map_eq_none_iff] at hhaltA
      exact hhaltA
    have hw : zA.Tape.write zA.Tape.head = zA.Tape := Tape.write_self _
    conv_rhs => rw [← hw]
    exact step_write (by simp [Mcomb, seqMachine, hAnone]; rfl)
  have h2 := seqMachine_right (machA M) machB tB _ zB hreachB
  rw [← hW_eq, ← hA_tape] at h2
  have htot : ReachesIn Mcomb (tA + 1 + tB)
      (TM0.init ((List.replicate n true).map some)) ⟨.inr zB.q, zB.Tape⟩ :=
    (h1.trans hbridge).trans h2
  have hhalt_comb : TM0.step Mcomb ⟨.inr zB.q, zB.Tape⟩ = none := by
    simp only [TM0.step, Option.map_eq_none_iff] at hhaltB ⊢
    simp [Mcomb, seqMachine, hhaltB]
  have hcode_eq : (negProg (F n)).code Nand.code =
      field ((F n).ancillas + 1) ++ field (n + (F n).ancillas) ++
      field ((F n).gates.length + 1) ++ (F n).gates.flatMap Nand.code ++
      [false] ++ field (F n).output.val ++ field (F n).output.val ++
      field (n + (F n).ancillas) := negProg_code (F n)
  rw [← hcode_eq] at hrightB
  refine ⟨⟨.inr zB.q, zB.Tape⟩, ⟨tA + 1 + tB, ?_, htot⟩, hhalt_comb, hrightB⟩
  simp only [List.length_replicate]
  have hW_len : (field n ++ field (F n).ancillas ++ field (F n).output.val ++
      field (F n).gates.length ++ (F n).gates.flatMap Nand.code).length ≤ 2 * (n + steps + 2) := by
    rw [← hW_eq, List.length_append]
    have hf : (field n).length = n + 1 := by simp [field]
    omega
  have hbase : n + steps + 2 ≤ (c + 3) * (n + 1) ^ (k + 1) := by
    have hpow1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos _)
    have hpow_le : (n + 1) ^ k ≤ (n + 1) ^ (k + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ k)
    have hn_le : n + 1 ≤ (n + 1) ^ (k + 1) := by
      have : (n + 1) ^ 1 ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      simpa using this
    have hsteps_le : steps ≤ c * (n + 1) ^ (k + 1) :=
      le_trans hle (Nat.mul_le_mul_left c hpow_le)
    nlinarith
  have hsq : (n + steps + 2) ^ 2 ≤ (c + 3) ^ 2 * (n + 1) ^ (2 * (k + 1)) := by
    have h1 : (n + steps + 2) ^ 2 ≤ ((c + 3) * (n + 1) ^ (k + 1)) ^ 2 :=
      Nat.pow_le_pow_left hbase 2
    rw [mul_pow, ← pow_mul, Nat.mul_comm (k + 1) 2] at h1
    exact h1
  have htB_le : tB ≤ 9000 * (n + steps + 2) ^ 2 := by
    have h1 : (field n ++ field (F n).ancillas ++ field (F n).output.val ++
        field (F n).gates.length ++ (F n).gates.flatMap Nand.code).length + 1 ≤
        3 * (n + steps + 2) := by omega
    have h2 : ((field n ++ field (F n).ancillas ++ field (F n).output.val ++
        field (F n).gates.length ++ (F n).gates.flatMap Nand.code).length + 1) ^ 2 ≤
        (3 * (n + steps + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
    nlinarith
  have hpos : 1 ≤ (n + steps + 2) ^ 2 := by nlinarith
  dsimp only [Ctot, Ktot]
  nlinarith

end PEqualBQP.Outside.L_end_6

theorem PEqualBQP.Outside.L_end_6 :
    ∀ L : PEqualBQP.UniformLanguages.DecisionLanguage,
      L ∈ PEqualBQP.UniformLanguages.UniformNand →
        Lᶜ ∈ PEqualBQP.UniformLanguages.UniformNand := by
  rintro L ⟨F, hUnif, hSize, hFresh, hAccept⟩
  refine ⟨fun n => PEqualBQP.Outside.L_end_6.negProg (F n),
    PEqualBQP.Outside.L_end_6.negProg_uniform F hUnif,
    PEqualBQP.Outside.L_end_6.negProg_polySize hSize,
    fun n => PEqualBQP.Outside.L_end_6.negProg_fresh (hFresh n),
    fun x => ?_⟩
  change x ∉ L ↔ PEqualBQP.UniformLanguages.answer (fun n => PEqualBQP.Outside.L_end_6.negProg (F n)) x = 1
  rw [hAccept x, PEqualBQP.Outside.L_end_6.negProg_answer]
