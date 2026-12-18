import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_end_5

open PEqualBQP.UniformLanguages
open Turing

abbrev Γ := Option Bool

def tp (l c : List Γ) : Tape Γ := ⟨c.headI, ListBlank.mk l, ListBlank.mk c.tail⟩

theorem mk_headI_tail (c : List Γ) : ListBlank.mk (c.headI :: c.tail) = ListBlank.mk c := by
  have h := ListBlank.cons_head_tail (ListBlank.mk c)
  rw [ListBlank.head_mk, ListBlank.tail_mk, ListBlank.cons_mk] at h
  exact h

theorem tp_right₀ (l c : List Γ) : (tp l c).right₀ = ListBlank.mk c := by
  change ListBlank.cons c.headI (ListBlank.mk c.tail) = _
  rw [ListBlank.cons_mk, mk_headI_tail]

section Gen

variable {Λ : Type} [Inhabited Λ]

def Rn (T : TM0.Machine Γ Λ) (a b : TM0.Cfg Γ Λ) (t : ℕ) : Prop :=
  (fun v : Option (TM0.Cfg Γ Λ) => v.bind (TM0.step T))^[t] (some a) = some b

def Rb (T : TM0.Machine Γ Λ) (a b : TM0.Cfg Γ Λ) (B : ℕ) : Prop := ∃ t ≤ B, Rn T a b t

theorem iter_none (T : TM0.Machine Γ Λ) :
    ∀ m, (fun v : Option (TM0.Cfg Γ Λ) => v.bind (TM0.step T))^[m] none = none
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply, Option.bind_none, iter_none T m]

theorem Rn_zero (T : TM0.Machine Γ Λ) (a : TM0.Cfg Γ Λ) : Rn T a a 0 := rfl

theorem Rn_trans {T : TM0.Machine Γ Λ} {a b c : TM0.Cfg Γ Λ} {t₁ t₂ : ℕ}
    (h₁ : Rn T a b t₁) (h₂ : Rn T b c t₂) : Rn T a c (t₁ + t₂) := by
  unfold Rn at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

theorem Rn_cons {T : TM0.Machine Γ Λ} {a b c : TM0.Cfg Γ Λ} {t : ℕ}
    (h₁ : TM0.step T a = some b) (h₂ : Rn T b c t) : Rn T a c (t + 1) := by
  unfold Rn at *
  rw [Function.iterate_succ_apply, Option.bind_some, h₁, h₂]

theorem Rn_one {T : TM0.Machine Γ Λ} {a b : TM0.Cfg Γ Λ}
    (h : TM0.step T a = some b) : Rn T a b 1 := Rn_cons h (Rn_zero T b)

theorem Rn_inv {T : TM0.Machine Γ Λ} {a b : TM0.Cfg Γ Λ} {t : ℕ} (h : Rn T a b (t + 1)) :
    ∃ a', TM0.step T a = some a' ∧ Rn T a' b t := by
  unfold Rn at h
  rw [Function.iterate_succ_apply, Option.bind_some] at h
  cases hs : TM0.step T a with
  | none => rw [hs, iter_none] at h; cases h
  | some a' => exact ⟨a', rfl, by rw [hs] at h; exact h⟩

theorem Rn_map {Λ' : Type} [Inhabited Λ'] {T : TM0.Machine Γ Λ} {T' : TM0.Machine Γ Λ'}
    (f : TM0.Cfg Γ Λ → TM0.Cfg Γ Λ')
    (hf : ∀ c c', TM0.step T c = some c' → TM0.step T' (f c) = some (f c')) :
    ∀ (t : ℕ) (a b : TM0.Cfg Γ Λ), Rn T a b t → Rn T' (f a) (f b) t
  | 0, a, b, h => by
    unfold Rn at h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    rw [h]; exact Rn_zero _ _
  | t + 1, a, b, h => by
    obtain ⟨a', h1, h2⟩ := Rn_inv h
    exact Rn_cons (hf _ _ h1) (Rn_map f hf t a' b h2)

theorem Rb_trans {T : TM0.Machine Γ Λ} {a b c : TM0.Cfg Γ Λ} {B₁ B₂ : ℕ}
    (h₁ : Rb T a b B₁) (h₂ : Rb T b c B₂) : Rb T a c (B₁ + B₂) := by
  obtain ⟨t₁, ht₁, r₁⟩ := h₁
  obtain ⟨t₂, ht₂, r₂⟩ := h₂
  exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, Rn_trans r₁ r₂⟩

theorem Rb_mono {T : TM0.Machine Γ Λ} {a b : TM0.Cfg Γ Λ} {B B' : ℕ}
    (h : Rb T a b B) (hB : B ≤ B') : Rb T a b B' := by
  obtain ⟨t, ht, r⟩ := h
  exact ⟨t, le_trans ht hB, r⟩

theorem Rn_Rb {T : TM0.Machine Γ Λ} {a b : TM0.Cfg Γ Λ} {t : ℕ} (h : Rn T a b t) : Rb T a b t :=
  ⟨t, le_refl _, h⟩

theorem stepR {T : TM0.Machine Γ Λ} {q q' : Λ} {l c : List Γ}
    (h : T q c.headI = some (q', .move .right)) :
    Rn T ⟨q, tp l c⟩ ⟨q', tp (c.headI :: l) c.tail⟩ 1 := by
  apply Rn_one
  change Option.map _ (T q c.headI) = _
  rw [h]
  rfl

theorem stepL {T : TM0.Machine Γ Λ} {q q' : Λ} {l c : List Γ}
    (h : T q c.headI = some (q', .move .left)) :
    Rn T ⟨q, tp l c⟩ ⟨q', tp l.tail (l.headI :: c)⟩ 1 := by
  apply Rn_one
  change Option.map _ (T q c.headI) = _
  rw [h]
  change some (⟨q', ⟨l.headI, ListBlank.mk l.tail, ListBlank.mk (c.headI :: c.tail)⟩⟩ : TM0.Cfg Γ Λ) = _
  rw [mk_headI_tail]
  rfl

theorem stepW {T : TM0.Machine Γ Λ} {q q' : Λ} {l c : List Γ} {y : Γ}
    (h : T q c.headI = some (q', .write y)) :
    Rn T ⟨q, tp l c⟩ ⟨q', tp l (y :: c.tail)⟩ 1 := by
  apply Rn_one
  change Option.map _ (T q c.headI) = _
  rw [h]
  rfl

theorem scanR {T : TM0.Machine Γ Λ} {q : Λ} :
    ∀ (w : List Bool) (l rest : List Γ),
      (∀ b ∈ w, T q (some b) = some (q, .move .right)) →
      Rn T ⟨q, tp l (w.map some ++ rest)⟩ ⟨q, tp (w.reverse.map some ++ l) rest⟩ w.length
  | [], l, rest, _ => Rn_zero _ _
  | b :: w, l, rest, h => by
    have h1 := stepR (T := T) (q := q) (q' := q) (l := l) (c := (b :: w).map some ++ rest)
      (h b List.mem_cons_self)
    have h2 := scanR w (some b :: l) rest (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
    have h3 := Rn_trans h1 h2
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append, List.length_cons] at h3 ⊢
    rw [Nat.add_comm]
    exact h3

theorem scanL {T : TM0.Machine Γ Λ} {q : Λ} :
    ∀ (v : List Bool) (x : Bool) (y : Γ) (l rest : List Γ),
      (∀ b ∈ x :: v, T q (some b) = some (q, .move .left)) →
      Rn T ⟨q, tp (v.map some ++ y :: l) (some x :: rest)⟩
        ⟨q, tp l (y :: (v.reverse.map some ++ some x :: rest))⟩ (v.length + 1)
  | [], x, y, l, rest, h => stepL (h x List.mem_cons_self)
  | b :: v, x, y, l, rest, h => by
    have h1 := stepL (T := T) (q := q) (q' := q) (l := (b :: v).map some ++ y :: l)
      (c := some x :: rest) (h x List.mem_cons_self)
    have h2 := scanL v b y l (some x :: rest) (by
      intro b' hb'
      rcases List.mem_cons.mp hb' with h' | h'
      · subst h'; exact h b' (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact h b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')))
    have h3 := Rn_trans h1 h2
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append, List.length_cons] at h3 ⊢
    rw [Nat.add_comm]
    exact h3

end Gen


theorem sR {Λ : Type} [Inhabited Λ] {T : TM0.Machine Γ Λ} {q q' : Λ} {l c : List Γ}
    (h : T q c.headI = some (q', .move .right)) :
    TM0.step T ⟨q, tp l c⟩ = some ⟨q', tp (c.headI :: l) c.tail⟩ := by
  change Option.map _ (T q c.headI) = _
  rw [h]
  rfl

theorem sL {Λ : Type} [Inhabited Λ] {T : TM0.Machine Γ Λ} {q q' : Λ} {l c : List Γ}
    (h : T q c.headI = some (q', .move .left)) :
    TM0.step T ⟨q, tp l c⟩ = some ⟨q', tp l.tail (l.headI :: c)⟩ := by
  change Option.map _ (T q c.headI) = _
  rw [h]
  change some (⟨q', ⟨l.headI, ListBlank.mk l.tail, ListBlank.mk (c.headI :: c.tail)⟩⟩ : TM0.Cfg Γ Λ) = _
  rw [mk_headI_tail]
  rfl

theorem sW {Λ : Type} [Inhabited Λ] {T : TM0.Machine Γ Λ} {q q' : Λ} {l c : List Γ} {y : Γ}
    (h : T q c.headI = some (q', .write y)) :
    TM0.step T ⟨q, tp l c⟩ = some ⟨q', tp l (y :: c.tail)⟩ := by
  change Option.map _ (T q c.headI) = _
  rw [h]
  rfl

inductive Ph | E | A1 | A2 | A3 | A4 | G | K | F | C | C2 | Em | Gm | Km | N | El | Gl | Kl | U | U1 | U2 | Zt
  deriving DecidableEq

instance : Fintype Ph where
  elems := {.E, .A1, .A2, .A3, .A4, .G, .K, .F, .C, .C2, .Em, .Gm, .Km, .N, .El, .Gl, .Kl,
    .U, .U1, .U2, .Zt}
  complete := by intro x; cases x <;> simp

abbrev PS := Fin 43 ⊕ (Fin 6 × Ph) ⊕ Bool

abbrev pre (i : Fin 43) : PS := .inl i
abbrev blk (b : Fin 6) (p : Ph) : PS := .inr (.inl (b, p))
abbrev pfin : PS := .inr (.inr false)
abbrev phalt : PS := .inr (.inr true)

def nx (i : ℕ) : PS := if h : i < 43 then pre ⟨i, h⟩ else blk 0 .E
def nb (b : Fin 6) : PS := if h : b.val + 1 < 6 then blk ⟨b.val + 1, h⟩ .E else pfin

def isH (b : Fin 6) : Prop := b = 0 ∨ b = 5
instance (b : Fin 6) : Decidable (isH b) := by unfold isH; infer_instance

def tag (b : Fin 6) : List Bool := if isH b then [true, false] else [true, true, false]

def postPre (j : ℕ) (a : Γ) : Option (PS × TM0.Stmt Γ) :=
  if j < 12 then
    (if j % 2 = 0 then some (nx (j + 1), .write (some true)) else some (nx (j + 1), .move .left))
  else if j = 12 then some (nx 13, .write none)
  else if j = 13 then some (nx 14, .move .right)
  else if j = 14 then
    (match a with
      | some true => some (nx 14, .move .right)
      | some false => some (nx 15, .write (some true))
      | none => none)
  else if j < 21 then some (nx (j + 1), .move .left)
  else if j = 21 then some (nx 22, .write (some false))
  else if j < 29 then some (nx (j + 1), .move .right)
  else if j = 29 then
    (match a with
      | some true => some (nx 29, .move .right)
      | some false => some (nx 30, .write (some true))
      | none => none)
  else if j < 36 then some (nx (j + 1), .move .left)
  else if j = 36 then some (nx 37, .write (some false))
  else some (nx (j + 1), .move .right)

def postBlk (b : Fin 6) : Ph → Γ → Option (PS × TM0.Stmt Γ)
  | .E, none => some (blk b .A1, .write (some true))
  | .E, some _ => some (blk b .E, .move .right)
  | .A1, _ => some (blk b .A2, .move .right)
  | .A2, _ => if isH b then some (blk b .G, .write (some false)) else some (blk b .A3, .write (some true))
  | .A3, _ => some (blk b .A4, .move .right)
  | .A4, _ => some (blk b .G, .write (some false))
  | .G, none => some (blk b .K, .move .right)
  | .G, some _ => some (blk b .G, .move .left)
  | .K, some true => some (blk b .K, .move .right)
  | .K, _ => some (blk b .F, .move .right)
  | .F, some true => some (blk b .C, .write (some false))
  | .F, _ => some (blk b .Zt, .move .right)
  | .C, _ => some (blk b .C2, .move .right)
  | .C2, some true => some (blk b .Em, .move .right)
  | .C2, _ => some (blk b .El, .move .right)
  | .Em, none => some (blk b .Gm, .write (some true))
  | .Em, some _ => some (blk b .Em, .move .right)
  | .Gm, none => some (blk b .Km, .move .right)
  | .Gm, some _ => some (blk b .Gm, .move .left)
  | .Km, some true => some (blk b .Km, .move .right)
  | .Km, _ => some (blk b .N, .move .right)
  | .N, some true => some (blk b .C, .write (some false))
  | .N, _ => some (blk b .N, .move .right)
  | .El, none => some (blk b .Gl, .write (some true))
  | .El, some _ => some (blk b .El, .move .right)
  | .Gl, none => some (blk b .Kl, .move .right)
  | .Gl, some _ => some (blk b .Gl, .move .left)
  | .Kl, some true => some (blk b .Kl, .move .right)
  | .Kl, _ => some (blk b .U, .move .right)
  | .U, some true => some (blk b .U2, .move .left)
  | .U, _ => some (blk b .U1, .write (some true))
  | .U1, _ => some (blk b .U, .move .right)
  | .U2, _ => some (blk b .Zt, .write (some false))
  | .Zt, none => some (nb b, .write (some false))
  | .Zt, some _ => some (blk b .Zt, .move .right)

def post : PS → Γ → Option (PS × TM0.Stmt Γ)
  | .inl i, a => postPre i.val a
  | .inr (.inl (b, p)), a => postBlk b p a
  | .inr (.inr false), none => some (phalt, .move .right)
  | .inr (.inr false), some _ => some (pfin, .move .left)
  | .inr (.inr true), _ => none

abbrev St (s : ℕ) := Fin (s + 1) ⊕ PS

instance instInhSt (s : ℕ) : Inhabited (St s) := ⟨.inl 0⟩

def mach {s : ℕ} (M : Machine s) : TM0.Machine Γ (St s) := fun q a =>
  match q with
  | .inl q =>
    match M q a with
    | some (q', act) => some (.inl q', act)
    | none => some (.inr (pre 0), .move .left)
  | .inr p => (post p a).map (fun x => (.inr x.1, x.2))

def cfr {s : ℕ} (p : PS) (g : List Γ) (Lr Bs : List Bool) : TM0.Cfg Γ (St s) :=
  ⟨.inr p, tp (Lr.map some ++ none :: g) (Bs.map some)⟩

section Cfr

variable {s : ℕ} {M : Machine s} {g : List Γ}

theorem mach_inr {p p' : PS} {a : Γ} {act : TM0.Stmt Γ} (h : post p a = some (p', act)) :
    mach M (.inr p) a = some (.inr p', act) := by
  change Option.map _ (post p a) = _
  rw [h]
  rfl

theorem rR {p p' : PS} {Lr Bs : List Bool} {b : Bool}
    (h : post p (some b) = some (p', .move .right)) :
    Rn (mach M) (cfr p g Lr (b :: Bs)) (cfr p' g (b :: Lr) Bs) 1 :=
  stepR (mach_inr h)

theorem rL {p p' : PS} {Lr Bs : List Bool} {a b : Bool}
    (h : post p (some b) = some (p', .move .left)) :
    Rn (mach M) (cfr p g (a :: Lr) (b :: Bs)) (cfr p' g Lr (a :: b :: Bs)) 1 :=
  stepL (mach_inr h)

theorem rW {p p' : PS} {Lr Bs : List Bool} {b b' : Bool}
    (h : post p (some b) = some (p', .write (some b'))) :
    Rn (mach M) (cfr p g Lr (b :: Bs)) (cfr p' g Lr (b' :: Bs)) 1 :=
  stepW (mach_inr h)

theorem rW0 {p p' : PS} {Lr : List Bool} {b' : Bool}
    (h : post p none = some (p', .write (some b'))) :
    Rn (mach M) (cfr p g Lr []) (cfr p' g Lr [b']) 1 :=
  stepW (mach_inr h)

theorem rScanR {p : PS} {Lr B1 B2 : List Bool}
    (h : ∀ b ∈ B1, post p (some b) = some (p, .move .right)) :
    Rn (mach M) (cfr p g Lr (B1 ++ B2)) (cfr p g (B1.reverse ++ Lr) B2) B1.length := by
  have := scanR (T := mach M) (q := .inr p) B1 (Lr.map some ++ none :: g) (B2.map some)
    (fun b hb => mach_inr (h b hb))
  unfold cfr
  simp only [List.map_append, List.append_assoc]
  exact this

theorem rGoStart {p p' : PS} {Lr Bs : List Bool} {x : Bool}
    (h : ∀ b, post p (some b) = some (p, .move .left))
    (h0 : post p none = some (p', .move .right)) :
    Rn (mach M) (cfr p g Lr (x :: Bs)) (cfr p' g [] (Lr.reverse ++ x :: Bs)) (Lr.length + 2) := by
  have h1 := scanL (T := mach M) (q := .inr p) Lr x none g (Bs.map some)
    (fun b _ => mach_inr (h b))
  have h2 := stepR (T := mach M) (q := .inr p) (q' := .inr p') (l := g)
    (c := none :: (Lr.reverse.map some ++ some x :: Bs.map some)) (mach_inr h0)
  have h3 := Rn_trans h1 h2
  unfold cfr
  simp only [List.map_append, List.map_cons, List.map_nil, List.nil_append]
  exact h3

theorem rGoEndW {p p' : PS} {Lr Bs : List Bool} {y : Bool}
    (h : ∀ b, post p (some b) = some (p, .move .right))
    (h0 : post p none = some (p', .write (some y))) :
    Rn (mach M) (cfr p g Lr Bs) (cfr p' g (Bs.reverse ++ Lr) [y]) (Bs.length + 1) := by
  have h1 := rScanR (M := M) (g := g) (p := p) (Lr := Lr) (B1 := Bs) (B2 := []) (fun b _ => h b)
  rw [List.append_nil] at h1
  exact Rn_trans h1 (rW0 h0)

theorem Rn_cast {a b b' : TM0.Cfg Γ (St s)} {t t' : ℕ} (h : Rn (mach M) a b t) (hb : b = b')
    (ht : t = t') : Rn (mach M) a b' t' := by
  subst hb; subst ht; exact h

end Cfr

theorem phaseA {s : ℕ} (M : Machine s) (l : List Γ) (x : Γ) (k o c : ℕ) (G : List Bool) :
    Rn (mach M) ⟨.inr (pre 0), tp l (x :: (field k ++ field o ++ field c ++ G).map some)⟩
      (cfr (blk 0 .E) l.tail.tail.tail.tail.tail.tail
        (true :: true :: true :: true :: true :: false :: (List.replicate o true ++ false ::
          List.replicate k true))
        (true :: (List.replicate c true ++ false :: G))) (49 + k + o) := by
  have hS : field k ++ field o ++ field c ++ G =
      List.replicate k true ++ false :: (List.replicate o true ++ false ::
        (List.replicate c true ++ false :: G)) := by
    simp [field, List.append_assoc]
  rw [hS]
  generalize List.replicate c true ++ false :: G = R2
  have p1 : Rn (mach M) ⟨.inr (pre 0), tp l (x :: (List.replicate k true ++ false ::
        (List.replicate o true ++ false :: R2)).map some)⟩
      (cfr (pre 14) l.tail.tail.tail.tail.tail.tail []
        ([true, true, true, true, true, true] ++ (List.replicate k true ++ false ::
        (List.replicate o true ++ false :: R2)))) 14 := by
    refine Rn_cons (sW rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sW rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sW rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sW rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sW rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sW rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sW rfl) ?_
    refine Rn_cons (sR rfl) ?_
    exact Rn_zero _ _
  generalize l.tail.tail.tail.tail.tail.tail = g at p1 ⊢
  have p2 := rScanR (M := M) (g := g) (p := pre 14) (Lr := [])
    (B1 := List.replicate (6 + k) true) (B2 := false :: (List.replicate o true ++ false :: R2))
    (fun b hb => by rw [List.eq_of_mem_replicate hb]; rfl)
  have e2 : List.replicate (6 + k) true ++ false :: (List.replicate o true ++ false :: R2) =
      [true, true, true, true, true, true] ++ (List.replicate k true ++ false ::
        (List.replicate o true ++ false :: R2)) := by
    rw [List.replicate_add]; rfl
  rw [e2] at p2
  have e3 : (List.replicate (6 + k) true).reverse ++ [] =
      true :: true :: true :: true :: true :: true :: List.replicate k true := by
    rw [List.append_nil, List.reverse_replicate, List.replicate_add]; rfl
  rw [e3] at p2
  have p3 : Rn (mach M) (cfr (pre 14) g
        (true :: true :: true :: true :: true :: true :: List.replicate k true)
        (false :: (List.replicate o true ++ false :: R2)))
      (cfr (pre 29) g
        (true :: true :: true :: true :: true :: true :: false :: List.replicate k true)
        (List.replicate o true ++ false :: R2)) 15 := by
    refine Rn_cons (sW rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sW rfl) ?_
    refine Rn_cons (sR rfl) ?_
    refine Rn_cons (sR rfl) ?_
    refine Rn_cons (sR rfl) ?_
    refine Rn_cons (sR rfl) ?_
    refine Rn_cons (sR rfl) ?_
    refine Rn_cons (sR rfl) ?_
    refine Rn_cons (sR rfl) ?_
    exact Rn_zero _ _
  have p4 := rScanR (M := M) (g := g) (p := pre 29)
    (Lr := true :: true :: true :: true :: true :: true :: false :: List.replicate k true)
    (B1 := List.replicate o true) (B2 := false :: R2)
    (fun b hb => by rw [List.eq_of_mem_replicate hb]; rfl)
  have e4 : (List.replicate o true).reverse ++
      true :: true :: true :: true :: true :: true :: false :: List.replicate k true =
      true :: true :: true :: true :: true :: true ::
        (List.replicate o true ++ false :: List.replicate k true) := by
    rw [List.reverse_replicate]
    have hc : ∀ (m : ℕ) (X : List Bool),
        List.replicate m true ++ true :: X = true :: (List.replicate m true ++ X) := by
      intro m X
      induction m with
      | zero => rfl
      | succ m ih => simp only [List.replicate_succ, List.cons_append, ih]
    rw [hc, hc, hc, hc, hc, hc]
  rw [e4] at p4
  have p5 : Rn (mach M) (cfr (pre 29) g
        (true :: true :: true :: true :: true :: true ::
          (List.replicate o true ++ false :: List.replicate k true))
        (false :: R2))
      (cfr (blk 0 .E) g
        (true :: true :: true :: true :: true :: false ::
          (List.replicate o true ++ false :: List.replicate k true))
        (true :: R2)) 14 := by
    refine Rn_cons (sW rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sL rfl) ?_
    refine Rn_cons (sW rfl) ?_
    refine Rn_cons (sR rfl) ?_
    refine Rn_cons (sR rfl) ?_
    refine Rn_cons (sR rfl) ?_
    refine Rn_cons (sR rfl) ?_
    refine Rn_cons (sR rfl) ?_
    refine Rn_cons (sR rfl) ?_
    exact Rn_zero _ _
  refine Rn_cast (Rn_trans (Rn_trans (Rn_trans (Rn_trans p1 p2) p3) p4) p5) rfl ?_
  simp only [List.length_replicate]
  omega


def tagR (b : Fin 6) : List Bool := if isH b then [true] else [true, true]

theorem field_len (n : ℕ) : (field n).length = n + 1 := by simp [field]

theorem tag_eq (b : Fin 6) : tag b = (tagR b).reverse ++ [false] := by
  unfold tag tagR
  split <;> rfl

section Blk

variable {s : ℕ} {M : Machine s} {g : List Γ}

theorem appendRet (b : Fin 6) (q1 q2 q3 q4 : Ph)
    (h1 : ∀ x, post (blk b q1) (some x) = some (blk b q1, .move .right))
    (h1' : post (blk b q1) none = some (blk b q2, .write (some true)))
    (h2 : ∀ x, post (blk b q2) (some x) = some (blk b q2, .move .left))
    (h2' : post (blk b q2) none = some (blk b q3, .move .right))
    (h3 : post (blk b q3) (some true) = some (blk b q3, .move .right))
    (h3' : post (blk b q3) (some false) = some (blk b q4, .move .right))
    (k : ℕ) (Z Lr Bs : List Bool) (hY : Lr.reverse ++ Bs = List.replicate k true ++ false :: Z) :
    Rb (mach M) (cfr (blk b q1) g Lr Bs)
      (cfr (blk b q4) g (false :: List.replicate k true) (Z ++ [true]))
      (3 * (Lr.length + Bs.length) + 8) := by
  have a1 := rGoEndW (M := M) (g := g) (Lr := Lr) (Bs := Bs) h1 h1'
  have a2 := rGoStart (M := M) (g := g) (Lr := Bs.reverse ++ Lr) (Bs := []) (x := true) h2 h2'
  have e : (Bs.reverse ++ Lr).reverse ++ [true] =
      List.replicate k true ++ (false :: (Z ++ [true])) := by
    rw [List.reverse_append, List.reverse_reverse, hY]; simp
  rw [e] at a2
  have a3 := rScanR (M := M) (g := g) (p := blk b q3) (Lr := []) (B1 := List.replicate k true)
    (B2 := false :: (Z ++ [true])) (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact h3)
  have a4 := rR (M := M) (g := g) (Lr := (List.replicate k true).reverse ++ [])
    (Bs := Z ++ [true]) h3'
  have hk : k ≤ Lr.length + Bs.length := by
    have := congrArg List.length hY
    simp only [List.length_append, List.length_reverse, List.length_replicate,
      List.length_cons] at this
    omega
  refine ⟨_, ?_, Rn_cast (Rn_trans (Rn_trans (Rn_trans a1 a2) a3) a4)
    (by simp [List.reverse_replicate]) rfl⟩
  simp only [List.length_append, List.length_reverse, List.length_replicate]
  omega

theorem markL (b : Fin 6) (q0 : Ph)
    (hT : post (blk b q0) (some true) = some (blk b .C, .write (some false)))
    (j : ℕ) (hF : ∀ x ∈ List.replicate j false,
      post (blk b q0) (some x) = some (blk b q0, .move .right))
    (A0r Rest : List Bool) :
    Rn (mach M) (cfr (blk b q0) g A0r (List.replicate j false ++ true :: Rest))
      (cfr (blk b .C2) g (false :: (List.replicate j false ++ A0r)) Rest) (j + 2) := by
  have a1 := rScanR (M := M) (g := g) (p := blk b q0) (Lr := A0r) (B1 := List.replicate j false)
    (B2 := true :: Rest) hF
  have a2 := rW (M := M) (g := g) (Lr := (List.replicate j false).reverse ++ A0r) (Bs := Rest) hT
  have a3 := rR (M := M) (g := g) (p := blk b .C) (p' := blk b .C2)
    (Lr := (List.replicate j false).reverse ++ A0r) (Bs := Rest) (b := false) rfl
  exact Rn_cast (Rn_trans (Rn_trans a1 a2) a3) (by rw [List.reverse_replicate]) (by simp)

theorem iterMore (b : Fin 6) (q0 : Ph)
    (hT : post (blk b q0) (some true) = some (blk b .C, .write (some false)))
    (j m : ℕ) (hF : ∀ x ∈ List.replicate j false,
      post (blk b q0) (some x) = some (blk b q0, .move .right))
    (k : ℕ) (Rst : List Bool) (D : ℕ) (hD : k + 2 * j + m + Rst.length + 3 ≤ D) :
    Rb (mach M)
      (cfr (blk b q0) g (false :: List.replicate k true)
        (List.replicate j false ++ List.replicate (m + 2) true ++ Rst ++ List.replicate j true))
      (cfr (blk b .N) g (false :: List.replicate k true)
        (List.replicate (j + 1) false ++ List.replicate (m + 1) true ++ Rst ++
          List.replicate (j + 1) true))
      (4 * D + 11) := by
  have e0 : List.replicate j false ++ List.replicate (m + 2) true ++ Rst ++ List.replicate j true =
      List.replicate j false ++ true ::
        (true :: (List.replicate m true ++ Rst ++ List.replicate j true)) := by
    simp [List.replicate_succ, List.append_assoc]
  rw [e0]
  have a1 := markL (M := M) (g := g) b q0 hT j hF (false :: List.replicate k true)
    (true :: (List.replicate m true ++ Rst ++ List.replicate j true))
  have a2 := rR (M := M) (g := g) (p := blk b .C2) (p' := blk b .Em)
    (Lr := false :: (List.replicate j false ++ false :: List.replicate k true))
    (Bs := List.replicate m true ++ Rst ++ List.replicate j true) (b := true) rfl
  have a3 := appendRet (M := M) (g := g) b .Em .Gm .Km .N (fun x => by cases x <;> rfl) rfl
    (fun x => by cases x <;> rfl) rfl rfl rfl k
    (List.replicate (j + 1) false ++ true :: (List.replicate m true ++ Rst ++ List.replicate j true))
    (true :: false :: (List.replicate j false ++ false :: List.replicate k true))
    (List.replicate m true ++ Rst ++ List.replicate j true)
    (by simp [List.replicate_succ', List.reverse_replicate])
  obtain ⟨t3, ht3, r3⟩ := a3
  refine ⟨_, ?_, Rn_cast (Rn_trans (Rn_trans a1 a2) r3) ?_ rfl⟩
  · simp only [List.length_cons, List.length_append, List.length_replicate] at ht3 ⊢
    omega
  · have hj : List.replicate (j + 1) true = List.replicate j true ++ [true] :=
      List.replicate_succ' ..
    rw [hj]
    simp only [List.append_assoc, List.cons_append]
    rfl

theorem iterLast (b : Fin 6) (q0 : Ph)
    (hT : post (blk b q0) (some true) = some (blk b .C, .write (some false)))
    (j : ℕ) (hF : ∀ x ∈ List.replicate j false,
      post (blk b q0) (some x) = some (blk b q0, .move .right))
    (k : ℕ) (Rst : List Bool) (D : ℕ) (hD : k + 2 * j + Rst.length + 4 ≤ D) :
    Rb (mach M)
      (cfr (blk b q0) g (false :: List.replicate k true)
        (List.replicate j false ++ List.replicate 1 true ++ (false :: Rst) ++
          List.replicate j true))
      (cfr (blk b .U) g (false :: List.replicate k true)
        (List.replicate (j + 1) false ++ (false :: Rst) ++ List.replicate (j + 1) true))
      (4 * D + 11) := by
  have e0 : List.replicate j false ++ List.replicate 1 true ++ (false :: Rst) ++
      List.replicate j true =
      List.replicate j false ++ true :: (false :: (Rst ++ List.replicate j true)) := by
    simp [List.append_assoc]
  rw [e0]
  have a1 := markL (M := M) (g := g) b q0 hT j hF (false :: List.replicate k true)
    (false :: (Rst ++ List.replicate j true))
  have a2 := rR (M := M) (g := g) (p := blk b .C2) (p' := blk b .El)
    (Lr := false :: (List.replicate j false ++ false :: List.replicate k true))
    (Bs := Rst ++ List.replicate j true) (b := false) rfl
  have a3 := appendRet (M := M) (g := g) b .El .Gl .Kl .U (fun x => by cases x <;> rfl) rfl
    (fun x => by cases x <;> rfl) rfl rfl rfl k
    (List.replicate (j + 1) false ++ false :: (Rst ++ List.replicate j true))
    (false :: false :: (List.replicate j false ++ false :: List.replicate k true))
    (Rst ++ List.replicate j true)
    (by simp [List.replicate_succ', List.reverse_replicate])
  obtain ⟨t3, ht3, r3⟩ := a3
  refine ⟨_, ?_, Rn_cast (Rn_trans (Rn_trans a1 a2) r3) ?_ rfl⟩
  · simp only [List.length_cons, List.length_append, List.length_replicate] at ht3 ⊢
    omega
  · have hj : List.replicate (j + 1) true = List.replicate j true ++ [true] :=
      List.replicate_succ' ..
    rw [hj]
    simp only [List.append_assoc, List.cons_append]

theorem loopN (b : Fin 6) (k o : ℕ) (Rst : List Bool) (D : ℕ)
    (hD : k + 2 * o + Rst.length + 4 ≤ D) :
    ∀ d j, j + d + 1 = o →
      Rb (mach M)
        (cfr (blk b .N) g (false :: List.replicate k true)
          (List.replicate j false ++ List.replicate (d + 1) true ++ (false :: Rst) ++
            List.replicate j true))
        (cfr (blk b .U) g (false :: List.replicate k true)
          (List.replicate o false ++ (false :: Rst) ++ List.replicate o true))
        ((d + 1) * (4 * D + 11))
  | 0, j, hj => by
    have h := iterLast (M := M) (g := g) b .N rfl j
      (fun x hx => by rw [List.eq_of_mem_replicate hx]; rfl) k Rst D
      (by omega)
    have ho : j + 1 = o := by omega
    subst ho
    exact Rb_mono h (by omega)
  | d + 1, j, hj => by
    have h1 := iterMore (M := M) (g := g) b .N rfl j d
      (fun x hx => by rw [List.eq_of_mem_replicate hx]; rfl) k
      (false :: Rst) D (by simp only [List.length_cons]; omega)
    have h2 := loopN b k o Rst D hD d (j + 1) (by omega)
    exact Rb_mono (Rb_trans h1 h2) (le_of_eq (by ring))

theorem copyAll (b : Fin 6) (k o : ℕ) (ho : 1 ≤ o) (Rst : List Bool) (D : ℕ)
    (hD : k + 2 * o + Rst.length + 4 ≤ D) :
    Rb (mach M)
      (cfr (blk b .F) g (false :: List.replicate k true) (List.replicate o true ++ (false :: Rst)))
      (cfr (blk b .U) g (false :: List.replicate k true)
        (List.replicate o false ++ (false :: Rst) ++ List.replicate o true))
      (o * (4 * D + 11)) := by
  obtain ⟨d, rfl⟩ : ∃ d, o = d + 1 := ⟨o - 1, by omega⟩
  cases d with
  | zero =>
    have h := iterLast (M := M) (g := g) b .F rfl 0 (by simp) k Rst D (by omega)
    simp only [List.replicate_zero, List.nil_append, List.append_nil] at h
    exact Rb_mono h (by omega)
  | succ d =>
    have h1 := iterMore (M := M) (g := g) b .F rfl 0 d (by simp) k (false :: Rst) D
      (by simp only [List.length_cons]; omega)
    have h2 := loopN (M := M) (g := g) b k (d + 1 + 1) Rst D hD d 1 (by omega)
    simp only [List.replicate_zero, List.nil_append, List.append_nil] at h1
    exact Rb_mono (Rb_trans h1 h2) (le_of_eq (by ring))

theorem Uloop (b : Fin 6) : ∀ (m : ℕ) (Lr rest : List Bool),
    Rn (mach M) (cfr (blk b .U) g Lr (List.replicate m false ++ true :: rest))
      (cfr (blk b .U) g (List.replicate m true ++ Lr) (true :: rest)) (2 * m)
  | 0, Lr, rest => Rn_zero _ _
  | m + 1, Lr, rest => by
    have a1 := rW (M := M) (g := g) (p := blk b .U) (p' := blk b .U1) (Lr := Lr)
      (Bs := List.replicate m false ++ true :: rest) (b := false) (b' := true) rfl
    have a2 := rR (M := M) (g := g) (p := blk b .U1) (p' := blk b .U) (Lr := Lr)
      (Bs := List.replicate m false ++ true :: rest) (b := true) rfl
    have a3 := Uloop b m (true :: Lr) rest
    refine Rn_cast (Rn_trans (Rn_trans a1 a2) a3) ?_ (by ring)
    rw [List.replicate_succ']
    simp

theorem block_ok (b : Fin 6) (k o c' : ℕ) (W Lr Bs : List Bool)
    (hY : Lr.reverse ++ Bs = field k ++ field o ++ field (c' + 1) ++ W) (D : ℕ)
    (hD : (field k ++ field o ++ field (c' + 1) ++ W).length + 2 * o + 10 ≤ D) :
    Rb (mach M) (cfr (blk b .E) g Lr Bs)
      (cfr (nb b) g
        (field k ++ field o ++ field (c' + 1) ++ W ++ tag b ++ List.replicate o true).reverse
        [false])
      ((o + 4) * (4 * D)) := by
  have hlen : Lr.length + Bs.length = (field k ++ field o ++ field (c' + 1) ++ W).length := by
    rw [← hY]; simp
  have hYl : (field k ++ field o ++ field (c' + 1) ++ W).length = k + o + c' + W.length + 4 := by
    simp [field]; omega
  have htag : (tag b).length ≤ 3 := by unfold tag; split <;> simp
  have htagR : (tagR b).length ≤ 2 := by unfold tagR; split <;> simp
  have a1 := rGoEndW (M := M) (g := g) (p := blk b .E) (p' := blk b .A1) (Lr := Lr) (Bs := Bs)
    (y := true) (fun x => rfl) rfl
  have a2 := rR (M := M) (g := g) (p := blk b .A1) (p' := blk b .A2) (Lr := Bs.reverse ++ Lr)
    (Bs := []) (b := true) rfl
  have a3 : ∃ t ≤ 3, Rn (mach M) (cfr (blk b .A2) g (true :: (Bs.reverse ++ Lr)) [])
      (cfr (blk b .G) g (tagR b ++ (Bs.reverse ++ Lr)) [false]) t := by
    by_cases hb : isH b
    · refine ⟨1, by omega, ?_⟩
      have : tagR b = [true] := by simp [tagR, hb]
      rw [this]
      exact rW0 (p' := blk b .G) (b' := false) (by simp [post, postBlk, hb])
    · refine ⟨3, le_refl _, ?_⟩
      have : tagR b = [true, true] := by simp [tagR, hb]
      rw [this]
      exact Rn_trans (Rn_trans (rW0 (p' := blk b .A3) (b' := true) (by simp [post, postBlk, hb]))
        (rR (p := blk b .A3) (p' := blk b .A4) (b := true) rfl))
        (rW0 (p := blk b .A4) (p' := blk b .G) (b' := false) rfl)
  obtain ⟨t3, ht3, r3⟩ := a3
  have a4 := rGoStart (M := M) (g := g) (p := blk b .G) (p' := blk b .K)
    (Lr := tagR b ++ (Bs.reverse ++ Lr)) (Bs := []) (x := false) (fun x => rfl) rfl
  have hY' : ∀ X, Lr.reverse ++ (Bs ++ X) = field k ++ field o ++ field (c' + 1) ++ W ++ X :=
    fun X => by rw [← List.append_assoc, hY]
  have eK : (tagR b ++ (Bs.reverse ++ Lr)).reverse ++ [false] =
      List.replicate k true ++ (false :: (List.replicate o true ++ (false ::
        (true :: (List.replicate c' true ++ false :: (W ++ tag b)))))) := by
    simp only [List.reverse_append, List.reverse_reverse, List.append_assoc]
    rw [hY', tag_eq]
    simp [field, List.append_assoc, List.replicate_succ]
  rw [eK] at a4
  have a5 := rScanR (M := M) (g := g) (p := blk b .K) (Lr := []) (B1 := List.replicate k true)
    (B2 := false :: (List.replicate o true ++ (false ::
        (true :: (List.replicate c' true ++ false :: (W ++ tag b))))))
    (fun x hx => by rw [List.eq_of_mem_replicate hx]; rfl)
  have a6 := rR (M := M) (g := g) (p := blk b .K) (p' := blk b .F)
    (Lr := (List.replicate k true).reverse ++ [])
    (Bs := List.replicate o true ++ (false ::
        (true :: (List.replicate c' true ++ false :: (W ++ tag b))))) (b := false) rfl
  have eA : (List.replicate k true).reverse ++ [] = List.replicate k true := by
    simp [List.reverse_replicate]
  rw [eA] at a5 a6
  have r6 := Rn_trans (Rn_trans (Rn_trans (Rn_trans (Rn_trans a1 a2) r3) a4) a5) a6
  rcases Nat.eq_zero_or_pos o with ho | ho
  · subst ho
    have a7 := rR (M := M) (g := g) (p := blk b .F) (p' := blk b .Zt)
      (Lr := false :: List.replicate k true)
      (Bs := true :: (List.replicate c' true ++ false :: (W ++ tag b))) (b := false) rfl
    have a8 := rGoEndW (M := M) (g := g) (p := blk b .Zt) (p' := nb b)
      (Lr := false :: false :: List.replicate k true)
      (Bs := true :: (List.replicate c' true ++ false :: (W ++ tag b))) (y := false)
      (fun x => rfl) rfl
    refine ⟨_, ?_, Rn_cast (Rn_trans (Rn_trans r6 a7) a8) ?_ rfl⟩
    · simp only [List.length_append, List.length_reverse, List.length_replicate,
        List.length_cons, field_len] at hlen hD ⊢
      omega
    · congr 1
      apply List.reverse_injective
      simp [field, List.reverse_append, List.reverse_replicate, List.append_assoc,
        List.replicate_succ]
  · have a7 := copyAll (M := M) (g := g) b k o ho
      (true :: (List.replicate c' true ++ false :: (W ++ tag b))) D
      (by simp only [List.length_cons, List.length_append, List.length_replicate,
            field_len] at hD ⊢
          omega)
    obtain ⟨t7, ht7, r7⟩ := a7
    have e8 : List.replicate o false ++ (false :: true ::
        (List.replicate c' true ++ false :: (W ++ tag b))) ++ List.replicate o true =
        List.replicate (o + 1) false ++ true ::
          (List.replicate c' true ++ false :: (W ++ tag b ++ List.replicate o true)) := by
      rw [List.replicate_succ']; simp [List.append_assoc]
    rw [e8] at r7
    have a8 := Uloop (M := M) (g := g) b (o + 1) (false :: List.replicate k true)
      (List.replicate c' true ++ false :: (W ++ tag b ++ List.replicate o true))
    have a9 := rL (M := M) (g := g) (p := blk b .U) (p' := blk b .U2) (a := true)
      (Lr := List.replicate o true ++ false :: List.replicate k true)
      (Bs := List.replicate c' true ++ false :: (W ++ tag b ++ List.replicate o true))
      (b := true) rfl
    have a10 := rW (M := M) (g := g) (p := blk b .U2) (p' := blk b .Zt)
      (Lr := List.replicate o true ++ false :: List.replicate k true)
      (Bs := true :: (List.replicate c' true ++ false :: (W ++ tag b ++ List.replicate o true)))
      (b := true) (b' := false) rfl
    have a11 := rGoEndW (M := M) (g := g) (p := blk b .Zt) (p' := nb b)
      (Lr := List.replicate o true ++ false :: List.replicate k true)
      (Bs := false :: true ::
        (List.replicate c' true ++ false :: (W ++ tag b ++ List.replicate o true))) (y := false)
      (fun x => rfl) rfl
    refine ⟨_, ?_, Rn_cast (Rn_trans (Rn_trans (Rn_trans (Rn_trans (Rn_trans r6 r7) a8) a9)
      a10) a11) ?_ rfl⟩
    · simp only [List.length_append, List.length_reverse, List.length_replicate,
        List.length_cons, field_len] at hlen hD ⊢
      have e1 : (o + 4) * (4 * D) = o * (4 * D) + 16 * D := by ring
      have e2 : o * (4 * D + 11) = o * (4 * D) + 11 * o := by ring
      rw [e1]; rw [e2] at ht7
      generalize o * (4 * D) = X at ht7 ⊢
      omega
    · congr 1
      apply List.reverse_injective
      simp [field, List.reverse_append, List.reverse_replicate, List.append_assoc,
        List.replicate_succ]

end Blk


def Zs (o : ℕ) : List Bool :=
  field 1 ++ field o ++ (field 2 ++ field o) ++ (field 2 ++ field o) ++ (field 2 ++ field o) ++
    (field 2 ++ field o) ++ (field 1 ++ field o)

def outW (k o c : ℕ) (G : List Bool) : List Bool :=
  field k ++ field o ++ field (c + 6) ++ G ++ Zs o

set_option maxHeartbeats 2000000 in
theorem post_ok {s : ℕ} (M : Machine s) (l : List Γ) (x : Γ) (k o c : ℕ) (G : List Bool) :
    Rb (mach M) ⟨.inr (pre 0), tp l (x :: (field k ++ field o ++ field c ++ G).map some)⟩
      (cfr phalt l.tail.tail.tail.tail.tail.tail [] (outW k o c G))
      (30 * ((field k ++ field o ++ field c ++ G).length + 8 * o + 40) ^ 2) := by
  have hnl : (field k ++ field o ++ field c ++ G).length = k + o + c + G.length + 3 := by
    simp [field]; omega
  rw [hnl]
  have h0 := phaseA M l x k o c G
  generalize l.tail.tail.tail.tail.tail.tail = g at h0 ⊢
  obtain ⟨D, hD⟩ : ∃ D, D = k + o + c + G.length + 3 + 8 * o + 40 := ⟨_, rfl⟩
  rw [← hD]
  have ex : ∀ (b : Fin 6) (W : List Bool),
      (field k ++ field o ++ field (c + 5 + 1) ++ W ++ tag b ++ List.replicate o true).reverse.reverse
        ++ [false] = field k ++ field o ++ field (c + 5 + 1) ++ (W ++ tag b ++ field o) := by
    intro b W; simp [field, List.append_assoc]
  have hY0 : (true :: true :: true :: true :: true :: false :: (List.replicate o true ++ false ::
      List.replicate k true)).reverse ++ (true :: (List.replicate c true ++ false :: G)) =
      field k ++ field o ++ field (c + 5 + 1) ++ G := by
    simp [field, List.reverse_append, List.reverse_replicate, List.append_assoc,
      List.replicate_succ]
  have hl : ∀ b : Fin 6, (tag b).length ≤ 3 := by intro b; unfold tag; split <;> simp
  have hfl : ∀ W : List Bool, (field k ++ field o ++ field (c + 5 + 1) ++ W).length =
      k + o + c + W.length + 9 := by
    intro W; simp only [List.length_append, field_len]; omega
  have t0 := hl 0; have t1 := hl 1; have t2 := hl 2; have t3 := hl 3; have t4 := hl 4
  have t5 := hl 5
  have b0 := block_ok (M := M) (g := g) 0 k o (c + 5) G _ _ hY0 D
    (by rw [hfl]; omega)
  have b1 := block_ok (M := M) (g := g) 1 k o (c + 5) (G ++ tag 0 ++ field o) _ [false]
    (ex 0 G) D (by rw [hfl]; simp only [List.length_append, field_len]; omega)
  have b2 := block_ok (M := M) (g := g) 2 k o (c + 5) (G ++ tag 0 ++ field o ++ tag 1 ++ field o)
    _ [false] (ex 1 _) D (by rw [hfl]; simp only [List.length_append, field_len]; omega)
  have b3 := block_ok (M := M) (g := g) 3 k o (c + 5)
    (G ++ tag 0 ++ field o ++ tag 1 ++ field o ++ tag 2 ++ field o)
    _ [false] (ex 2 _) D (by rw [hfl]; simp only [List.length_append, field_len]; omega)
  have b4 := block_ok (M := M) (g := g) 4 k o (c + 5)
    (G ++ tag 0 ++ field o ++ tag 1 ++ field o ++ tag 2 ++ field o ++ tag 3 ++ field o)
    _ [false] (ex 3 _) D (by rw [hfl]; simp only [List.length_append, field_len]; omega)
  have b5 := block_ok (M := M) (g := g) 5 k o (c + 5)
    (G ++ tag 0 ++ field o ++ tag 1 ++ field o ++ tag 2 ++ field o ++ tag 3 ++ field o ++
      tag 4 ++ field o)
    _ [false] (ex 4 _) D (by rw [hfl]; simp only [List.length_append, field_len]; omega)
  have fn := rGoStart (M := M) (g := g) (p := pfin) (p' := phalt)
    (Lr := (field k ++ field o ++ field (c + 5 + 1) ++
      (G ++ tag 0 ++ field o ++ tag 1 ++ field o ++ tag 2 ++ field o ++ tag 3 ++ field o ++
      tag 4 ++ field o) ++ tag 5 ++ List.replicate o true).reverse)
    (Bs := []) (x := false) (fun x => rfl) rfl
  have h1 : (o + 4) * (4 * D) ≤ 4 * (D * D) := by
    have : o + 4 ≤ D := by omega
    calc (o + 4) * (4 * D) ≤ D * (4 * D) := Nat.mul_le_mul_right _ this
      _ = 4 * (D * D) := by ring
  have h2 : 40 * D ≤ D * D := Nat.mul_le_mul_right D (by omega)
  have hfnl : (field k ++ field o ++ field (c + 5 + 1) ++
      (G ++ tag 0 ++ field o ++ tag 1 ++ field o ++ tag 2 ++ field o ++ tag 3 ++ field o ++
      tag 4 ++ field o) ++ tag 5 ++ List.replicate o true).reverse.length + 2 ≤ 2 * D := by
    simp only [List.length_reverse, List.length_append, List.length_replicate, field_len]
    omega
  have hall := Rb_trans (Rb_trans (Rb_trans (Rb_trans (Rb_trans (Rb_trans (Rb_trans
    (Rn_Rb h0) (Rb_mono b0 h1)) (Rb_mono b1 h1)) (Rb_mono b2 h1)) (Rb_mono b3 h1))
    (Rb_mono b4 h1)) (Rb_mono b5 h1)) (Rb_mono (Rn_Rb fn) hfnl)
  have e5 : (field k ++ field o ++ field (c + 5 + 1) ++
      (G ++ tag 0 ++ field o ++ tag 1 ++ field o ++ tag 2 ++ field o ++ tag 3 ++ field o ++
      tag 4 ++ field o) ++ tag 5 ++ List.replicate o true).reverse.reverse ++ [false] =
      outW k o c G := by
    have h56 : c + 5 + 1 = c + 6 := rfl
    rw [h56]
    simp [outW, Zs, tag, isH, field, List.append_assoc]
  rw [e5] at hall
  refine Rb_mono hall ?_
  rw [sq]
  generalize D * D = Y at h2 ⊢
  omega

section Sem

theorem onQubit_mulVec {w : ℕ} (q : Fin w) (U : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Amp w)
    (y : Bits w) :
    (onQubit q U).mulVec ψ y =
      U (y q) 0 * ψ (Function.update y q 0) + U (y q) 1 * ψ (Function.update y q 1) := by
  classical
  have hc : ∀ b : Fin 2, ∀ j, j ≠ q → y j = Function.update y q b j :=
    fun b j hj => (Function.update_of_ne hj _ _).symm
  simp only [Matrix.mulVec, dotProduct, onQubit, Matrix.of_apply]
  rw [Fintype.sum_eq_add (Function.update y q 0) (Function.update y q 1)]
  · rw [ite_eq_left (fun j hj => hc 0 j hj), ite_eq_left (fun j hj => hc 1 j hj)]
    simp
  · intro h
    have := congrFun h q
    simp at this
  · rintro x ⟨h0, h1⟩
    rw [ite_eq_right, zero_mul]
    intro hx
    have hx' : x = Function.update y q (x q) := by
      funext j
      by_cases hj : j = q
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact (hx j hj).symm
    have h2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
    rcases h2 (x q) with h | h
    · exact h0 (hx'.trans (by rw [h]))
    · exact h1 (hx'.trans (by rw [h]))

theorem onQubit_comp {w : ℕ} (q : Fin w) (A B : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Amp w) :
    (onQubit q A).mulVec ((onQubit q B).mulVec ψ) = (onQubit q (A * B)).mulVec ψ := by
  funext y
  simp only [onQubit_mulVec]
  simp [Function.update_idem, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem onQubit_X {w : ℕ} (q : Fin w) (ψ : Amp w) (y : Bits w) :
    (onQubit q matX).mulVec ψ y = ψ (Function.update y q (1 - y q)) := by
  rw [onQubit_mulVec]
  have h2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
  rcases h2 (y q) with h | h <;> simp [h, matX]

theorem hmat : matH * matT * matT * matT * matT * matH = matX := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hω2 : omega ^ 2 = Complex.I := by
    unfold omega
    rw [div_pow, hs]
    linear_combination (1 / 2 : ℂ) * Complex.I_sq
  have hTT : matT * matT = matS := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matT, matS, Matrix.mul_apply, Fin.sum_univ_two, ← hω2, sq]
  have hSS : matS * matS = matZ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matS, matZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hcc : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← sq, hs]; norm_num
  have hHZH : matH * (matZ * matH) = matX := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matH, matZ, matX, Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp only [neg_div, one_div] <;>
      first
        | ring1
        | linear_combination 2 * hcc
  rw [mul_assoc matH matT matT, hTT, mul_assoc (matH * matS) matT matT, hTT,
    mul_assoc matH matS matS, hSS, mul_assoc, hHZH]

def xg {w : ℕ} (q : Fin w) : List (QGate w) := [.H q, .T q, .T q, .T q, .T q, .H q]

theorem runQ_xg {w : ℕ} (q : Fin w) (φ : Amp w) :
    runQ (xg q) φ = (onQubit q matX).mulVec φ := by
  change (onQubit q matH).mulVec ((onQubit q matT).mulVec ((onQubit q matT).mulVec
    ((onQubit q matT).mulVec ((onQubit q matT).mulVec ((onQubit q matH).mulVec φ))))) = _
  rw [onQubit_comp, onQubit_comp, onQubit_comp, onQubit_comp, onQubit_comp, hmat]

theorem runQ_append {w : ℕ} (l₁ l₂ : List (QGate w)) (ψ : Amp w) :
    runQ (l₁ ++ l₂) ψ = runQ l₂ (runQ l₁ ψ) := by
  unfold runQ; rw [List.foldl_append]

theorem probOne_X {w : ℕ} (q : Fin w) (φ : Amp w) :
    probOne q ((onQubit q matX).mulVec φ) = (∑ y, Complex.normSq (φ y)) - probOne q φ := by
  have h2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
  have hinv : Function.Involutive (fun y : Bits w => Function.update y q (1 - y q)) := by
    intro y
    funext j
    by_cases hj : j = q
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  set G : Bits w → ℝ := fun z => if z q = 0 then Complex.normSq (φ z) else 0 with hG
  have step1 : probOne q ((onQubit q matX).mulVec φ) = ∑ y, G (hinv.toPerm _ y) := by
    unfold probOne
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [onQubit_X, Function.Involutive.coe_toPerm, hG]
    rcases h2 (y q) with h | h <;> simp [h]
  rw [step1, Equiv.sum_comp (hinv.toPerm _) G]
  unfold probOne
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [hG]
  rcases h2 (y q) with h | h <;> simp [h]

def xform {n : ℕ} (C : Program QGate n) : Program QGate n :=
  ⟨C.ancillas, C.output, C.gates ++ xg C.output⟩

theorem acc_xform (F : ∀ n, Program QGate n) (x : Word) :
    acceptance (fun n => xform (F n)) x = 1 - acceptance F x := by
  unfold acceptance
  simp only [xform]
  rw [runQ_append, runQ_xg, probOne_X, runQ_mass]
  congr 1
  classical
  simp [ket, apply_ite Complex.normSq]

theorem code_xform {n : ℕ} (C : Program QGate n) :
    (xform C).code QGate.code =
      outW C.ancillas C.output.val C.gates.length (C.gates.flatMap QGate.code) := by
  simp [Program.code, xform, outW, Zs, xg, QGate.code, List.flatMap_append, List.append_assoc]

theorem code_len {w : ℕ} (g : QGate w) : (QGate.code g).length ≤ 3 * w + 4 := by
  cases g with
  | rnand g =>
    have := g.a.isLt; have := g.b.isLt; have := g.dst.isLt
    simp [QGate.code, Nand.code, field]; omega
  | H q => have := q.isLt; simp [QGate.code, field]; omega
  | T q => have := q.isLt; simp [QGate.code, field]; omega
  | CNOT c t => have := c.isLt; have := t.isLt; simp [QGate.code, field]; omega

theorem flat_len {w : ℕ} : ∀ gs : List (QGate w),
    (gs.flatMap QGate.code).length ≤ gs.length * (3 * w + 4)
  | [] => by simp
  | g :: gs => by
    have h1 := code_len g
    have h2 := flat_len gs
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    nlinarith

end Sem

section Tr

variable {Λ : Type} [Fintype Λ] [Inhabited Λ]

noncomputable def eqv0 : Λ ≃ Fin (Fintype.card Λ - 1 + 1) :=
  (Fintype.equivFin Λ).trans (finCongr (Nat.sub_add_cancel Fintype.card_pos).symm)

noncomputable def eqv (d : Λ) : Λ ≃ Fin (Fintype.card Λ - 1 + 1) :=
  eqv0.trans (Equiv.swap (eqv0 d) 0)

theorem eqv_d (d : Λ) : eqv d d = 0 := by
  simp only [eqv, Equiv.trans_apply, Equiv.swap_apply_left]

noncomputable def trM (d : Λ) (T : TM0.Machine Γ Λ) : Machine (Fintype.card Λ - 1) :=
  fun q a => (T ((eqv d).symm q) a).map (fun p => (eqv d p.1, p.2))

theorem trM_step (d : Λ) (T : TM0.Machine Γ Λ) (c c' : TM0.Cfg Γ Λ)
    (h : TM0.step T c = some c') :
    TM0.step (trM d T) ⟨eqv d c.q, c.Tape⟩ = some ⟨eqv d c'.q, c'.Tape⟩ := by
  rcases c with ⟨q, tape⟩
  simp only [TM0.step, Option.map_eq_some_iff] at h ⊢
  rcases h with ⟨⟨q', act⟩, hm, rfl⟩
  refine ⟨(eqv d q', act), ?_, ?_⟩
  · simp [trM, hm]
  · cases act <;> rfl

end Tr

theorem sim_step {s : ℕ} (M : Machine s) (c₁ c₂ : TM0.Cfg Γ (Fin (s + 1)))
    (h : TM0.step M c₁ = some c₂) :
    TM0.step (mach M) ⟨.inl c₁.q, c₁.Tape⟩ = some ⟨.inl c₂.q, c₂.Tape⟩ := by
  rcases c₁ with ⟨q, T⟩
  simp only [TM0.step, Option.map_eq_some_iff] at h ⊢
  rcases h with ⟨⟨q', act⟩, hm, rfl⟩
  refine ⟨(.inl q', act), ?_, ?_⟩
  · simp [mach, hm]
  · cases act <;> rfl

theorem halt_step {s : ℕ} (M : Machine s) (z : TM0.Cfg Γ (Fin (s + 1)))
    (hz : TM0.step M z = none) :
    TM0.step (mach M) ⟨.inl z.q, z.Tape⟩ = some ⟨.inr (pre 0), z.Tape.move .left⟩ := by
  rcases z with ⟨q, T⟩
  simp only [TM0.step, Option.map_eq_none_iff] at hz
  simp [TM0.step, mach, hz]

theorem tape_eq_tp (T : Tape Γ) (c : List Γ) (h : T.right₀ = ListBlank.mk c) :
    ∃ l, T = tp l c := by
  rcases T with ⟨hd, L, R⟩
  obtain ⟨l, rfl⟩ : ∃ l, L = ListBlank.mk l := ListBlank.induction_on L (fun l => ⟨l, rfl⟩)
  refine ⟨l, ?_⟩
  change ListBlank.cons hd R = _ at h
  have h1 := congrArg ListBlank.head h
  have h2 := congrArg ListBlank.tail h
  rw [ListBlank.head_cons, ListBlank.head_mk] at h1
  rw [ListBlank.tail_cons, ListBlank.tail_mk] at h2
  subst h1; subst h2; rfl

theorem tp_move_left (l c : List Γ) : (tp l c).move .left = tp l.tail (l.headI :: c) := by
  change (⟨l.headI, ListBlank.mk l.tail, ListBlank.cons c.headI (ListBlank.mk c.tail)⟩ : Tape Γ) = _
  rw [ListBlank.cons_mk, mk_headI_tail]
  rfl

theorem arith1 (P k o c n G : ℕ) (hP : n + k + c ≤ P) (ho : o < n + k)
    (hG : G ≤ c * (3 * (n + k) + 4)) :
    30 * (k + o + c + G + 3 + 8 * o + 40) ^ 2 ≤ 108000 * (P + 1) ^ 4 := by
  have hc : c ≤ P := by omega
  have hnk : n + k ≤ P := by omega
  have hm : c * (n + k) ≤ P * P := Nat.mul_le_mul hc hnk
  have hG' : G ≤ 3 * (P * P) + 4 * P := by
    have : c * (3 * (n + k) + 4) = 3 * (c * (n + k)) + 4 * c := by ring
    omega
  have h1 : k + o + c + G + 3 + 8 * o + 40 ≤ 60 * (P + 1) ^ 2 := by
    have : (P + 1) ^ 2 = P * P + 2 * P + 1 := by ring
    rw [this]
    generalize P * P = Y at *
    omega
  calc 30 * (k + o + c + G + 3 + 8 * o + 40) ^ 2 ≤ 30 * (60 * (P + 1) ^ 2) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
    _ = 108000 * (P + 1) ^ 4 := by ring

theorem arith2 (a b cM K0 st : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hst : st ≤ cM * a) :
    st + 1 + K0 * b ≤ (cM + 1 + K0) * (a * b) := by
  have h1 : a ≤ a * b := by nlinarith
  have h2 : b ≤ a * b := by nlinarith
  have h3 : 1 ≤ a * b := le_trans ha h1
  have h4 : cM * a ≤ cM * (a * b) := Nat.mul_le_mul_left cM h1
  have h5 : K0 * b ≤ K0 * (a * b) := Nat.mul_le_mul_left K0 h2
  calc st + 1 + K0 * b ≤ cM * (a * b) + a * b + K0 * (a * b) := by omega
    _ = (cM + 1 + K0) * (a * b) := by ring

set_option maxHeartbeats 1000000 in
theorem main : ∀ L : DecisionLanguage, L ∈ BQP → Lᶜ ∈ BQP := by
  rintro L ⟨F, ⟨s, M, cM, kM, hrun⟩, ⟨Cs, Ks, hsize⟩, hacc⟩
  refine ⟨fun n => xform (F n), ?_, ?_, ?_⟩
  · refine ⟨Fintype.card (St s) - 1, trM (.inl default) (mach M),
      cM + 1 + 108000 * (Cs + 1) ^ 4, kM + Ks * 4, fun n => ?_⟩
    obtain ⟨z, ⟨⟨⟨steps, heval⟩, hle⟩⟩, hhalt, hright⟩ := hrun n
    have r1 : Rn M (TM0.init ((List.replicate n true).map some)) z steps := heval
    have r2 := Rn_map (fun c : TM0.Cfg Γ (Fin (s + 1)) => (⟨.inl c.q, c.Tape⟩ : TM0.Cfg Γ (St s)))
      (fun c c' h => sim_step M c c' h) steps _ _ r1
    have r3 := Rn_one (halt_step M z hhalt)
    obtain ⟨gz, hz⟩ := tape_eq_tp z.Tape (((F n).code QGate.code).map some) hright
    have ez : z.Tape.move .left = tp gz.tail (gz.headI :: ((F n).code QGate.code).map some) := by
      rw [hz, tp_move_left]
    rw [ez] at r3
    have r4 := post_ok M gz.tail gz.headI (F n).ancillas (F n).output.val (F n).gates.length
      ((F n).gates.flatMap QGate.code)
    have rall := Rb_trans (Rn_Rb (Rn_trans r2 r3)) r4
    obtain ⟨t, ht, rt⟩ := rall
    have rtr := Rn_map (fun c : TM0.Cfg Γ (St s) =>
        (⟨eqv (.inl default) c.q, c.Tape⟩ : TM0.Cfg Γ (Fin (Fintype.card (St s) - 1 + 1))))
      (fun c c' h => trM_step (.inl default) (mach M) c c' h) t _ _ rt
    refine ⟨⟨eqv (.inl default) (.inr phalt), tp (none :: gz.tail.tail.tail.tail.tail.tail.tail)
      ((outW (F n).ancillas (F n).output.val (F n).gates.length
        ((F n).gates.flatMap QGate.code)).map some)⟩, ⟨⟨⟨t, ?_⟩, ?_⟩⟩, ?_, ?_⟩
    · have hinit : (TM0.init (List.map some (List.replicate n true)) :
          TM0.Cfg Γ (Fin (Fintype.card (St s) - 1 + 1))) =
          ⟨eqv (Λ := St s) (.inl default) (.inl default),
            Tape.mk₁ (List.map some (List.replicate n true))⟩ := by
        show (⟨default, Tape.mk₁ (List.map some (List.replicate n true))⟩ :
          TM0.Cfg Γ (Fin (Fintype.card (St s) - 1 + 1))) = _
        rw [eqv_d, Fin.default_eq_zero]
      have rtr' := rtr
      unfold Rn at rtr'
      change (flip Option.bind (TM0.step (trM (.inl default) (mach M))))^[t]
        (some (TM0.init (List.map some (List.replicate n true)))) = _
      rw [hinit]
      exact rtr'
    · have hS := hsize n
      have ho := (F n).output.isLt
      have hG := flat_len (F n).gates
      have hb : 1 ≤ (n + 1) ^ Ks := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have ha : 1 ≤ (n + 1) ^ kM := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have hlen : ((field (F n).ancillas ++ field (F n).output.val ++ field (F n).gates.length ++
          (F n).gates.flatMap QGate.code)).length =
          (F n).ancillas + (F n).output.val + (F n).gates.length +
            ((F n).gates.flatMap QGate.code).length + 3 := by
        simp only [List.length_append, field_len]; omega
      rw [hlen] at ht
      have hA := arith1 (Cs * (n + 1) ^ Ks) (F n).ancillas (F n).output.val (F n).gates.length n
        ((F n).gates.flatMap QGate.code).length (by omega) ho hG
      have hQ : Cs * (n + 1) ^ Ks + 1 ≤ (Cs + 1) * (n + 1) ^ Ks := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hQ4 : (Cs * (n + 1) ^ Ks + 1) ^ 4 ≤ (Cs + 1) ^ 4 * ((n + 1) ^ Ks) ^ 4 := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hQ 4
      have hst : steps ≤ cM * (n + 1) ^ kM := by
        simpa only [List.length_replicate] using hle
      have hfin := arith2 ((n + 1) ^ kM) (((n + 1) ^ Ks) ^ 4) cM (108000 * (Cs + 1) ^ 4) steps ha
        (Nat.one_le_pow _ _ hb) hst
      have hexp : (n + 1) ^ (kM + Ks * 4) = (n + 1) ^ kM * ((n + 1) ^ Ks) ^ 4 := by
        rw [pow_add, pow_mul]
      simp only [List.length_replicate]
      rw [hexp]
      calc t ≤ steps + 1 + 30 * ((F n).ancillas + (F n).output.val + (F n).gates.length +
            ((F n).gates.flatMap QGate.code).length + 3 + 8 * (F n).output.val + 40) ^ 2 := ht
        _ ≤ steps + 1 + 108000 * (Cs * (n + 1) ^ Ks + 1) ^ 4 := Nat.add_le_add_left hA _
        _ ≤ steps + 1 + 108000 * (Cs + 1) ^ 4 * ((n + 1) ^ Ks) ^ 4 := by
          rw [Nat.mul_assoc]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hQ4) _
        _ ≤ _ := hfin
    · have hn : ∀ a, trM (.inl default) (mach M) (eqv (.inl default) (.inr phalt)) a = none := by
        intro a; unfold trM; rw [Equiv.symm_apply_apply]; rfl
      show Option.map _ (trM (.inl default) (mach M) (eqv (.inl default) (.inr phalt)) _) = none
      rw [hn]; rfl
    · show (tp _ _).right₀ = ListBlank.mk (List.map some ((xform (F n)).code QGate.code))
      rw [tp_right₀, code_xform]
  · refine ⟨Cs + 6, Ks, fun n => ?_⟩
    have h1 := hsize n
    have h2 : 1 ≤ (n + 1) ^ Ks := Nat.one_le_pow _ _ (Nat.succ_pos n)
    simp only [xform, xg, List.length_append, List.length_cons, List.length_nil]
    nlinarith
  · intro x
    rw [acc_xform]
    have h := hacc x
    constructor
    · intro hx
      have := h.2 hx
      linarith
    · intro hx
      have := h.1 (not_not.mp hx)
      linarith

end PEqualBQP.Outside.L_end_5

theorem PEqualBQP.Outside.L_end_5 :
    ∀ L : PEqualBQP.UniformLanguages.DecisionLanguage,
      L ∈ PEqualBQP.UniformLanguages.BQP →
        Lᶜ ∈ PEqualBQP.UniformLanguages.BQP :=
  PEqualBQP.Outside.L_end_5.main
