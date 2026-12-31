import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_end_25.U

namespace Compl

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

end Compl

namespace Inter

namespace PairMod
open List (length_append length_cons length_nil length_replicate length_reverse flatMap_cons flatMap_nil singleton_append append_assoc append_nil cons_append map_cons map_nil map_append reverse_cons reverse_reverse nil_append)
open PEqualBQP.UniformLanguages Turing
namespace Lang
private abbrev Env:=List ℕ
private def read(i:ℕ) (v:Env):ℕ:=v[i]?.getD 0
private inductive Num:(Env→ℕ)→Prop
 | const (a:ℕ):Num (fun _=>a)
 | var (i:ℕ):Num (read i)
 | add {f g}:Num f→Num g→Num (fun v=>f v+g v)
 | sub {f g}:Num f→Num g→Num (fun v=>f v-g v)
 | mul {f g}:Num f→Num g→Num (fun v=>f v*g v)
private inductive Print:(Env→Word)→Prop
 | fieldOf {f}:Num f→Print (fun v=>field (f v))
 | nil:Print (fun _=>[])
 | append {f g}:Print f→Print g→Print (fun v=>f v++g v)
end Lang
namespace Lang
private theorem Num.pow{f} (hf:Num f) (k:ℕ):Num (fun v=>f v^k):=by
 induction k with
 | zero=>simpa using (Num.const 1)
 | succ k ih=>simp only[pow_succ]; exact ih.mul hf
end Lang
namespace CB
private abbrev Cfg(s:ℕ):=TM0.Cfg (Option Bool) (Fin (s+1))
private abbrev tick{s:ℕ} (M:Machine s) (v:Option (Cfg s)):=v.bind (TM0.step M)
private def clearFrom(T:Tape (Option Bool)) (n:ℕ):Prop:=
 ∀i:ℕ,n≤ i→T.nth (i:ℤ)=none
private theorem advance{s:ℕ}(M:Machine s)(u v:Cfg s)(n:ℕ)
  (h:TM0.step M u=some v) (hc:clearFrom u.Tape n):
  clearFrom v.Tape (n+1):=by
 simp only[TM0.step,Option.map_eq_some_iff] at h
 rcases h with ⟨⟨r,act⟩,hm,rfl⟩
 intro i hi
 cases act with
 | write a=>
  change (u.Tape.write a).nth (i:ℤ)=none
  rw[Tape.write_nth,ite_eq_right (by omega)]
  exact hc i (by omega)
 | move d=>
  change (u.Tape.move d).nth (i:ℤ)=none
  cases d with
  | left=>
   rw[Tape.move_left_nth,show (i:ℤ)-1=((i-1:ℕ):ℤ) by omega]
   exact hc _ (by omega)
  | right=>
   rw[Tape.move_right_nth,show (i:ℤ)+1=((i+1:ℕ):ℤ) by omega]
   exact hc _ (by omega)
private theorem emptyArea{s:ℕ}(M:Machine s)(w:Word)(k:ℕ)(z:Cfg s)
  (h:(tick M)^[k] (some (TM0.init (w.map some)))=some z):
  clearFrom z.Tape (w.length+k):=by
 induction k generalizing z with
 | zero=>
  simp only[Function.iterate_zero_apply,Option.some.injEq] at h
  subst z
  intro i hi
  change (Tape.mk' (ListBlank.mk []) (ListBlank.mk (w.map some))).nth (i:ℤ)=none
  rw[Tape.mk'_nth_nat,ListBlank.nth_mk]
  exact List.getI_eq_default _ (by simpa using hi)
 | succ k ih=>
  rw[Function.iterate_succ_apply'] at h
  cases ht:(tick M)^[k] (some (TM0.init (w.map some))) with
  | none=>
   rw[ht] at h
   change (none:Option (Cfg s))=some z at h
   cases h
  | some u=>
   rw[ht] at h
   exact advance M u z (w.length+k) h (ih u ht)
private theorem output_bound{s:ℕ}(M:Machine s)(w v:Word)(t:ℕ)
  (h:OutputsWithin M w v t):v.length≤w.length+t:=by
 rcases h with ⟨z,⟨⟨⟨k,he⟩,hle⟩⟩,_,hr⟩
 change k≤t at hle
 by_contra! hgt
 have hm:w.length+t<(v.map some).length:=by simpa using hgt
 have hb:=emptyArea M w k z he (w.length+t) (by omega)
 rw[←Tape.right₀_nth,hr,ListBlank.nth_mk,List.getI_eq_getElem _ hm,
   List.getElem_map] at hb
 cases hb
private theorem bump(n c k:ℕ):n+c*(n+1)^k+1≤(c+1)*(n+1)^(k+1):=by
 have hp:1≤(n+1)^k:=Nat.one_le_pow _ _ (by omega)
 have h1:(n+1)^k≤(n+1)^(k+1):=by
  rw[pow_succ]
  exact Nat.le_mul_of_pos_right _ (by omega)
 have h2:n+1≤(n+1)^(k+1):=by
  rw[pow_succ]
  exact Nat.le_mul_of_pos_left _ hp
 have h3:=Nat.mul_le_mul_left c h1
 rw[Nat.add_mul,one_mul]
 omega
end CB
namespace BindTM
private abbrev Cfg(s:ℕ):=TM0.Cfg (Option Bool) (Fin (s+1))
private abbrev tick{s:ℕ} (M:Machine s) (v:Option (Cfg s)):=v.bind (TM0.step M)
private def inl{s:ℕ} (r:ℕ) (q:Fin (s+1)):Fin (s+r+1+1):=⟨q.val,by omega⟩
private def inr(s:ℕ) {r:ℕ} (q:Fin (r+1)):Fin (s+r+1+1):=⟨s+1+q.val,by omega⟩
private def liftC{a b:ℕ} (f:Fin (a+1)→Fin (b+1)) (z:Cfg a):Cfg b:=⟨f z.q,z.Tape⟩
private def join{s r:ℕ} (M:Machine s) (N:Machine r):Machine (s+r+1):=fun q a=>
 if h:q.val<s+1 then
  match M ⟨q.val,h⟩ a with
  | some (j,u)=>some (inl r j,u)
  | none=>some (inr s (0:Fin (r+1)),.write a)
 else (N ⟨q.val-(s+1),by omega⟩ a).map (fun ju=>(inr s ju.1,ju.2))
private theorem sim{a b:ℕ}(M:Machine a)(P:Machine b)(f:Fin (a+1)→Fin (b+1))
  (h:∀q c j u,M q c=some (j,u)→P (f q) c=some (f j,u))
  (x y:Cfg a) (k:ℕ) (he:(tick M)^[k] (some x)=some y):
  (tick P)^[k] (some (liftC f x))=some (liftC f y):=by
 induction k generalizing y with
 | zero=>
  simp only[Function.iterate_zero_apply,Option.some.injEq] at he ⊢
  rw[he]
 | succ k ih=>
  rw[Function.iterate_succ_apply'] at he ⊢
  cases hw:(tick M)^[k] (some x) with
  | none=>rw[hw] at he; change (none:Option (Cfg a))=some y at he; cases he
  | some z=>
   rw[hw] at he
   rw[ih z hw]
   change TM0.step M z=some y at he
   simp only[TM0.step,Option.map_eq_some_iff] at he
   rcases he with ⟨⟨j,u⟩,hh,rfl⟩
   change (P (f z.q) z.Tape.head).map _=_
   rw[h _ _ _ _ hh]
   cases u <;> rfl
private theorem left_sim{s r:ℕ}(M:Machine s)(N:Machine r) (q c j u)
  (h:M q c=some (j,u)):join M N (inl r q) c=some (inl r j,u):=by
 simp[join,inl,q.isLt,h]
private theorem right_step{s r:ℕ}(M:Machine s)(N:Machine r)(q:Fin (r+1)) (c):
  join M N (inr s q) c=(N q c).map (fun ju=>(inr s ju.1,ju.2)):=by
 have ha:¬(inr s q).val<s+1:=by simp only[inr]; omega
 simp only[join,dite_eq_right ha]
 have hq:(⟨(inr s q).val-(s+1),by simp only[inr]; omega⟩:Fin (r+1))=q:=by
  apply Fin.ext
  simp only[inr]
  omega
 rw[hq]
private def Clean{s:ℕ} (M:Machine s) (x y:Word) (t:ℕ):Prop:=
 ∃(k:ℕ) (z:Cfg s),k≤t∧(tick M)^[k] (some (TM0.init (x.map some)))=some z∧
  TM0.step M z=none∧z.Tape=Tape.mk₁ (y.map some)
private theorem transport{s r:ℕ}(M:Machine s)(N:Machine r)(x y:Word)(i j t l:ℕ)
  (h:Clean M x y i) (v:Cfg r) (hl:l≤j)
  (hr:(tick N)^[l] (some (TM0.init (y.map some)))=some v)
  (hn:TM0.step N v=none) (ht:j+(i+1)≤t):
  ∃k,k≤t∧(tick (join M N))^[k] (some (TM0.init (x.map some)))=
   some (liftC (inr s) v)∧TM0.step (join M N) (liftC (inr s) v)=none:=by
 obtain ⟨k,u,hk,he,hh,hy⟩:=h
 have h1:=sim M (join M N) (inl r) (left_sim M N) _ _ _ he
 have h2:tick (join M N) (some (liftC (inl r) u))=
   some (liftC (inr s) (TM0.init (y.map some):Cfg r)):=by
  have hu:M u.q u.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hh
  have hw:join M N (inl r u.q) u.Tape.head=
    some (inr s (0:Fin (r+1)),.write u.Tape.head):=by
   simp[join,inl,u.q.isLt,hu]
  change (join M N (inl r u.q) u.Tape.head).map _=_
  rw[hw]
  change some (⟨inr s (0:Fin (r+1)),u.Tape.write u.Tape.head⟩:Cfg (s+r+1))=_
  rw[Tape.write_self,hy]
  rfl
 have h3:=sim N (join M N) (inr s) (by
  intro q c a d hstep
  rw[right_step,hstep]
  rfl) (TM0.init (y.map some)) v l hr
 have htime:l+(k+1)≤t:=by omega
 refine ⟨l+(k+1),htime,?_,?_⟩
 ·change (tick (join M N))^[l+(k+1)] (some (liftC (inl r) (TM0.init (x.map some):Cfg s)))=_
  rw[Function.iterate_add_apply,Function.iterate_succ_apply' _ k,h1,h2,h3]
 ·have hnv:N v.q v.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hn
  change (join M N (inr s v.q) v.Tape.head).map _=none
  rw[right_step,hnv]
  rfl
private theorem bind_clean{s r:ℕ}(M:Machine s)(N:Machine r)(x y z:Word)(i j t:ℕ)
  (h:Clean M x y i) (g:Clean N y z j) (ht:j+(i+1)≤t):
  Clean (join M N) x z t:=by
 obtain ⟨l,v,hl,hr,hn,hz⟩:=g
 obtain ⟨k,hk,he,hh⟩:=transport M N x y i j t l h v hl hr hn ht
 exact ⟨k,liftC (inr s) v,hk,he,hh,hz⟩
private def PC{ι:Type} (x y:ι→Word):Prop:=
 ∃(s:ℕ) (M:Machine s) (a p:ℕ),∀i,Clean M (x i) (y i) (a*((x i).length+1)^p)
private theorem forget{s:ℕ}{M:Machine s}{x y:Word}{t:ℕ}(h:Clean M x y t):
  OutputsWithin M x y t:=by
 obtain ⟨k,u,hk,he,hh,hy⟩:=h
 refine ⟨u,⟨⟨⟨k,he⟩,hk⟩⟩,hh,?_⟩
 rw[hy]
 exact Tape.mk'_right₀ _ _
private theorem clock{s:ℕ}{M:Machine s}{x y:Word}(a p b q:ℕ)
  (h:Clean M x y (a*(x.length+1)^p)):
  b*(y.length+1)^q+(a*(x.length+1)^p+1)≤
   ((a+1)+b*(a+1)^q)*(x.length+1)^(p+(p+1)*q):=by
 let u:=x.length+1
 have hu:1≤u:=Nat.succ_pos _
 have ha:y.length+1≤(a+1)*u^(p+1):=
  le_trans (Nat.succ_le_succ (CB.output_bound M _ _ _ (forget h)))
   (CB.bump _ a p)
 have hM:a*u^p+1≤(a+1)*u^(p+(p+1)*q):=by
  calc
   _≤(a+1)*u^p:=by
    rw[Nat.add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ hu) _
   _≤_:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (Nat.le_add_right _ _))
 have hN:b*(y.length+1)^q≤(b*(a+1)^q)*u^(p+(p+1)*q):=by
  calc
   _≤b*((a+1)*u^(p+1))^q:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
   _=(b*(a+1)^q)*u^((p+1)*q):=by rw[mul_pow,pow_mul,mul_assoc]
   _≤_:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (Nat.le_add_left _ _))
 rw[Nat.add_mul,Nat.add_comm _ (a*_+1)]
 exact Nat.add_le_add hM hN
private theorem seqC{ι:Type}{x y z:ι→Word}(h:PC x y)(g:PC y z):
  PC x z:=by
 obtain ⟨s,M,a,p,run⟩:=h
 obtain ⟨r,N,b,q,run'⟩:=g
 refine ⟨s+r+1,join M N,(a+1)+b*(a+1)^q,p+(p+1)*q,fun i=>?_⟩
 exact bind_clean M N _ _ _ _ _ _ (run i) (run' i) (clock a p b q (run i))
end BindTM
namespace UG
private inductive Cmd where
 | scan (d:Dir)
 | move (d:Dir)
 | put (b:Bool)
private abbrev Code:=List Cmd
private abbrev Config(s:ℕ):=TM0.Cfg (Option Bool) (Fin (s+1))
private abbrev Store:=Tape (Option Bool)
private def pc(p r:Code):Fin (p.length+1):=⟨p.length-r.length,by omega⟩
private def next{s:ℕ} (q:Fin (s+1)):Fin (s+1):=⟨min (q.val+1) s,by omega⟩
private def machine(p:Code):Machine p.length:=fun q a=>
 match p[q.val]? with
 | none=>none
 | some (.move d)=>some (next q,.move d)
 | some (.put b)=>some (next q,.write (some b))
 | some (.scan d)=>
  match a with
  | some _=>some (q,.move d)
  | none=>some (next q,.write none)
private def cfg(p r:Code) (t:Store):Config p.length:=⟨pc p r,t⟩
private abbrev tick(p:Code) (v:Option (Config p.length)):=v.bind (TM0.step (machine p))
private def runs(p:Code) (r:Code) (t:Store) (r':Code) (t':Store) (k:ℕ):Prop:=
 (tick p)^[k] (some (cfg p r t))=some (cfg p r' t')
private theorem chain{p r r' r'':Code}{t t' t'':Store}{k j:ℕ}
  (h:runs p r t r' t' k) (h':runs p r' t' r'' t'' j):
  runs p r t r'' t'' (j+k):=by
 unfold runs at*
 rw[Function.iterate_add_apply,h,h']
private theorem fetch{p r:Code}{c:Cmd}(h:(c::r)<:+p):
  p[(pc p (c::r)).val]?=some c:=by
 obtain ⟨a,rfl⟩:=h
 have hv:(pc (a++c::r) (c::r)).val=a.length:=by
  simp[pc]
 rw[hv,List.getElem?_append_right (le_refl _)]
 simp
private theorem advance{p r:Code}{c:Cmd}(h:(c::r)<:+p):
  next (pc p (c::r))=pc p r:=by
 have ht:=h.length_le
 rw[length_cons] at ht
 apply Fin.ext
 simp only[pc,next,length_cons]
 omega
private theorem move{p r:Code}{d:Dir}(h:(Cmd.move d::r)<:+p)(t:Store):
  runs p (.move d::r) t r (t.move d) 1:=by
 change (machine p (pc p (.move d::r)) t.head).map _=_
 simp only[machine,fetch h,advance h]
 rfl
private theorem put{p r:Code}{b:Bool}(h:(Cmd.put b::r)<:+p)(t:Store):
  runs p (.put b::r) t r (t.write (some b)) 1:=by
 change (machine p (pc p (.put b::r)) t.head).map _=_
 simp only[machine,fetch h,advance h]
 rfl
private theorem scan_more{p r:Code}{d:Dir}(h:(Cmd.scan d::r)<:+p)
  (t:Store) {b:Bool} (ht:t.head=some b):
  runs p (.scan d::r) t (.scan d::r) (t.move d) 1:=by
 change (machine p (pc p (.scan d::r)) t.head).map _=_
 have hm:machine p (pc p (.scan d::r)) t.head=
   some (pc p (.scan d::r),.move d):=by simp only[machine,fetch h,ht]
 rw[hm]
 rfl
private theorem scan_empty{p r:Code}{d:Dir}(h:(Cmd.scan d::r)<:+p)
  (t:Store) (ht:t.head=none):runs p (.scan d::r) t r t 1:=by
 change (machine p (pc p (.scan d::r)) t.head).map _=_
 have hm:machine p (pc p (.scan d::r)) t.head=
   some (pc p r,.write t.head):=by simp only[machine,fetch h,ht,advance h]
 rw[hm]
 change some (⟨pc p r,t.write t.head⟩:Config p.length)=_
 rw[Tape.write_self]
 rfl
private theorem halt(p:Code) (t:Store):TM0.step (machine p) (cfg p [] t)=none:=by
 simp[TM0.step,machine,cfg,pc]
private def right(l r:Word):Store:=Tape.mk₂ (l.map some) (r.map some)
private def left(l r:Word):Store:=
 ⟨(ListBlank.mk (l.map some)).head,(ListBlank.mk (l.map some)).tail,ListBlank.mk (r.map some)⟩
private theorem turn_left(l r:Word):(right l r).move .left=left l r:=by
 simp only[right,left,Tape.mk₂,Tape.move,Tape.mk',ListBlank.cons_head_tail]
private theorem turn_right(l r:Word):(left l r).move .right=right l r:=by
 rw[←turn_left,Tape.move_left_right]
private theorem scan_right{p r:Code}(h:(Cmd.scan .right::r)<:+p)(l x:Word):
  runs p (.scan .right::r) (right l x) r (right (x.reverse++l) []) (x.length+1):=by
 induction x generalizing l with
 | nil=>exact scan_empty h _ rfl
 | cons b x ih=>
  have hs:runs p (.scan .right::r) (right l (b::x)) (.scan .right::r)
    (right (b::l) x) 1:=scan_more h _ (b:=b) rfl
  simpa only[reverse_cons,append_assoc,singleton_append,length_cons]
   using chain hs (ih (b::l))
private theorem scan_left{p r:Code}(h:(Cmd.scan .left::r)<:+p)(x rgt:Word):
  runs p (.scan .left::r) (left x rgt) r (left [] (x.reverse++rgt)) (x.length+1):=by
 induction x generalizing rgt with
 | nil=>exact scan_empty h _ rfl
 | cons b x ih=>
  have hs:runs p (.scan .left::r) (left (b::x) rgt) (.scan .left::r)
    (left x (b::rgt)) 1:=scan_more h _ (b:=b) rfl
  simpa only[reverse_cons,append_assoc,singleton_append,length_cons]
   using chain hs (ih (b::rgt))
private def emit(d:Dir):Word→Code
 | []=>[]
 | b::xs=>.put b::.move d::emit d xs
private theorem emit_right{p r:Code}(x l:Word)(h:(emit .right x++r)<:+p):
  runs p (emit .right x++r) (right l []) r (right (x.reverse++l) []) (2*x.length):=by
 induction x generalizing l with
 | nil=>rfl
 | cons b x ih=>
  have h1:(Cmd.put b::.move .right::(emit .right x++r))<:+p:=h
  have h2:=(List.suffix_cons _ _).trans h1
  have h3:=(List.suffix_cons _ _).trans h2
  have hs:runs p (emit .right (b::x)++r) (right l []) (emit .right x++r)
    (right (b::l) []) (1+1):=chain (put h1 _) (move h2 _)
  simpa only[reverse_cons,append_assoc,singleton_append,length_cons,
   Nat.mul_add,Nat.mul_one] using chain hs (ih (b::l) h3)
private theorem emit_left{p r:Code}(x rgt:Word)(h:(emit .left x++r)<:+p):
  runs p (emit .left x++r) (left [] rgt) r (left [] (x.reverse++rgt)) (2*x.length):=by
 induction x generalizing rgt with
 | nil=>rfl
 | cons b x ih=>
  have h1:(Cmd.put b::.move .left::(emit .left x++r))<:+p:=h
  have h2:=(List.suffix_cons _ _).trans h1
  have h3:=(List.suffix_cons _ _).trans h2
  have hs:runs p (emit .left (b::x)++r) (left [] rgt) (emit .left x++r)
    (left [] (b::rgt)) (1+1):=chain (put h1 _) (move h2 _)
  simpa only[reverse_cons,append_assoc,singleton_append,length_cons,
   Nat.mul_add,Nat.mul_one] using chain hs (ih (b::rgt) h3)
private def wrap(a b:Word):Code:=
 .scan .right::(emit .right b++
  (.move .left::.scan .left::(emit .left a.reverse++[.move .right])))
private theorem wrap_runs(a b x:Word):
  runs (wrap a b) (wrap a b) (right [] x) [] (right [] (a++x++b))
   (2*x.length+2*a.length+3*b.length+4):=by
 let p:=wrap a b
 let last:Code:=[.move .right]
 let lp:=emit .left a.reverse++last
 let back:Code:=.move .left::.scan .left::lp
 let rp:=emit .right b++back
 have h1:(Cmd.scan .right::rp)<:+p:=⟨[],rfl⟩
 have h2:(emit .right b++back)<:+p:=(List.suffix_cons _ _).trans h1
 have h3:(Cmd.move .left::.scan .left::lp)<:+p:=
  (List.suffix_append _ _).trans h2
 have h4:(Cmd.scan .left::lp)<:+p:=(List.suffix_cons _ _).trans h3
 have h5:(emit .left a.reverse++last)<:+p:=(List.suffix_cons _ _).trans h4
 have h6:(Cmd.move .right::[])<:+p:=(List.suffix_append _ _).trans h5
 have s1:=scan_right h1 [] x
 rw[append_nil] at s1
 have s2:=emit_right b x.reverse h2
 rw[←List.reverse_append] at s2
 have s3:=move h3 (right (x++b).reverse [])
 rw[turn_left] at s3
 have s4:=scan_left h4 (x++b).reverse []
 rw[reverse_reverse,append_nil,length_reverse,length_append] at s4
 have s5:=emit_left a.reverse (x++b) h5
 rw[reverse_reverse,←append_assoc,length_reverse] at s5
 have s6:=move h6 (left [] (a++x++b))
 rw[turn_right] at s6
 have h:=chain (chain (chain (chain (chain s1 s2) s3) s4) s5) s6
 convert h using 1
 ·rfl
 ·omega
end UG
namespace CG
private theorem clean_wrap{ι:Type}(x:ι→Word)(a b:Word):
  BindTM.PC x (fun i=>a++x i++b):=by
 let p:=UG.wrap a b
 refine ⟨p.length,UG.machine p,2*a.length+3*b.length+4,1,fun i=>?_⟩
 have h0:UG.cfg p p (UG.right [] (x i))=TM0.init ((x i).map some):=by
  have hz:UG.pc p p=0:=by apply Fin.ext; simp[UG.pc]
  unfold UG.cfg
  rw[hz]
  rfl
 have hr:=UG.wrap_runs a b (x i)
 change UG.runs p p (UG.right [] (x i)) []
  (UG.right [] (a++x i++b)) _ at hr
 unfold UG.runs at hr
 rw[h0] at hr
 refine ⟨_,_,?_,hr,UG.halt p _,rfl⟩
 rw[pow_one,Nat.mul_add,Nat.mul_one]
 have hmul:=Nat.mul_le_mul_right (x i).length (show 2≤2*a.length+3*b.length+4 by omega)
 omega
end CG
namespace Reg
open BindTM
open UG (right left turn_left turn_right)
variable {s:ℕ}
private def R(q:Fin (s+1)) (l r:Word):Cfg s:=⟨q,right l r⟩
private def L(q:Fin (s+1)) (l r:Word):Cfg s:=⟨q,left l r⟩
private def run(M:Machine s) (x y:Cfg s) (k:ℕ):Prop:=
 (tick M)^[k] (some x)=some y
private theorem chain{M:Machine s}{x y z:Cfg s}{i j:ℕ}
  (f:run M x y i) (g:run M y z j):run M x z (i+j):=by
 unfold run at*
 rw[Nat.add_comm,Function.iterate_add_apply,f,g]
private theorem moveL{M:Machine s}{q q':Fin (s+1)}(l r:Word)
  (h:M q (right l r).head=some (q',.move .left)):
  run M (R q l r) (L q' l r) 1:=by
 change (M q (right l r).head).map _=_
 rw[h]
 change some (⟨q',(right l r).move .left⟩:Cfg s)=_
 rw[turn_left]
 rfl
private theorem moveR{M:Machine s}{q q':Fin (s+1)}(l r:Word)
  (h:M q (left l r).head=some (q',.move .right)):
  run M (L q l r) (R q' l r) 1:=by
 change (M q (left l r).head).map _=_
 rw[h]
 change some (⟨q',(left l r).move .right⟩:Cfg s)=_
 rw[turn_right]
 rfl
private def embed(i:ℕ) (q:Fin (s+1)):Fin (i+s+1):=⟨i+q.val,by omega⟩
private def seek(i:ℕ) (M:Machine s):Machine (i+s):=fun q a=>
 if h:q.val< i then
  if a=some false then some (⟨q.val+1,by omega⟩,.move .right)
  else some (q,.move .right)
 else (M ⟨q.val-i,by omega⟩ a).map (fun p=>(embed i p.1,p.2))
private theorem seek_step(i:ℕ)(M:Machine s)(q:Fin (s+1))(a:Option Bool):
  seek i M (embed i q) a=(M q a).map (fun p=>(embed i p.1,p.2)):=by
 have h:¬(embed i q).val< i:=by simp only[embed]; omega
 simp only[seek,dite_eq_right h]
 have e:(⟨(embed i q).val-i,by simp only[embed]; omega⟩:Fin (s+1))=q:=by
  apply Fin.ext
  simp only[embed]
  omega
 rw[e]
private def cntAt(s i j:ℕ) (h:j≤ i):Fin (i+s+1):=⟨j,by omega⟩
private theorem cross(M:Machine s)(i j:ℕ)(hj:j< i)(n:ℕ)(l r:Word):
  run (seek i M) (R (cntAt s i j hj.le) l (field n++r))
   (R (cntAt s i (j+1) hj) ((field n).reverse++l) r) (field n).length:=by
 induction n generalizing l with
 | zero=>
  have hs:seek i M (cntAt s i j hj.le) (some false)=
    some (cntAt s i (j+1) hj,.move .right):=by
   simp[seek,cntAt,hj]
  change (seek i M (cntAt s i j hj.le) (some false)).map _=_
  rw[hs]
  rfl
 | succ n ih=>
  have hs:seek i M (cntAt s i j hj.le) (some true)=
    some (cntAt s i j hj.le,.move .right):=by
   simp[seek,cntAt,hj]
  have h:run (seek i M)
    (R (cntAt s i j hj.le) l (true::(field n++r)))
    (R (cntAt s i j hj.le) (true::l) (field n++r)) 1:=by
   change (seek i M (cntAt s i j hj.le) (some true)).map _=_
   rw[hs]
   rfl
  have he:field (n+1)=true::field n:=by rw[field,List.replicate_succ]; rfl
  rw[he,cons_append,reverse_cons,append_assoc,
   singleton_append,length_cons,Nat.add_comm (field n).length 1]
  exact chain h (ih (true::l))
private theorem seek_fields(M:Machine s)(i:ℕ)(xs:List ℕ)(j:ℕ)
  (hj:j+xs.length=i) (l r:Word):
  run (seek i M)
   (R (cntAt s i j (by omega)) l (xs.flatMap field++r))
   (R (embed i (0:Fin (s+1))) ((xs.flatMap field).reverse++l) r)
   (xs.flatMap field).length:=by
 induction xs generalizing j l with
 | nil=>
  simp only[length_nil,Nat.add_zero] at hj
  subst j
  rfl
 | cons n xs ih=>
  rw[length_cons] at hj
  have h₁:=cross M i j (by omega) n l (xs.flatMap field++r)
  have h₂:=ih (j+1) (by omega) ((field n).reverse++l)
  rw[flatMap_cons,append_assoc,List.reverse_append,
   append_assoc,length_append]
  exact chain h₁ h₂
private theorem seek_clean(i:ℕ)(M:Machine s)(xs:List ℕ)(hx:xs.length=i)
  (r y:Word) (t k:ℕ) (z:Cfg s)
  (h:run M (R 0 (xs.flatMap field).reverse r) z k)
  (hh:TM0.step M z=none) (hy:z.Tape=Tape.mk₁ (y.map some))
  (ht:(xs.flatMap field).length+k≤t):
  Clean (seek i M) (xs.flatMap field++r) y t:=by
 have h₀:=seek_fields M i xs 0 (by omega) [] r
 rw[append_nil] at h₀
 have h₁:=sim M (seek i M) (embed i) (by
  intro q a j u hu
  rw[seek_step,hu]
  rfl) _ _ _ h
 have h₂:run (seek i M)
   (R (embed i (0:Fin (s+1))) (xs.flatMap field).reverse r) (liftC (embed i) z) k:=h₁
 refine ⟨_,liftC (embed i) z,ht,chain h₀ h₂,?_,hy⟩
 have hn:M z.q z.Tape.head=none:=by
  simpa only[TM0.step,Option.map_eq_none_iff] using hh
 change (seek i M (embed i z.q) z.Tape.head).map _=none
 rw[seek_step,hn]
 rfl
end Reg
namespace Reg
open BindTM
private def carry(b:Bool):Fin 6:=if b then 2 else 1
private def relay(b:Bool):Fin 6:=if b then 4 else 3
private def push(b:Bool):Machine 5:=fun q a=>
 match q.val with
 | 0=>some (carry b,.move .left)
 | 1=>some (match a with | none=>5 | some d=>relay d,.write (some false))
 | 2=>some (match a with | none=>5 | some d=>relay d,.write (some true))
 | 3=>some (1,.move .left)
 | 4=>some (2,.move .left)
 | _=>none
private theorem carry_run(b d:Bool)(l r:Word):
  run (push b) (L (carry d) l r) (R 5 [] (l.reverse++d::r)) (2*l.length+1):=by
 induction l generalizing d r with
 | nil=>cases d <;> rfl
 | cons a l ih=>
  have h:run (push b) (L (carry d) (a::l) r) (L (carry a) l (d::r)) 2:=by
   cases a <;> cases d <;> rfl
  rw[reverse_cons,append_assoc,singleton_append,length_cons,
   show 2*(l.length+1)+1=2+(2*l.length+1) by omega]
  exact chain h (ih a (d::r))
private theorem push_run(b:Bool)(p r:Word):
  run (push b) (R 0 p.reverse r) (R 5 [] (p++b::r)) (2*p.length+2):=by
 have h:run (push b) (R 0 p.reverse r) (L (carry b) p.reverse r) 1:=
  moveL _ _ rfl
 have h':=carry_run b b p.reverse r
 rw[reverse_reverse,length_reverse] at h'
 rw[show 2*p.length+2=1+(2*p.length+1) by omega]
 exact chain h h'
private def pop(keepZero:Bool):Machine 9:=fun q a=>
 match q.val with
 | 0=>if keepZero && decide (a=some false) then some (9,.move .left)
     else some (1,.move .left)
 | 1=>
  match a with
  | none=>some (5,.move .right)
  | some d=>some (if d then 3 else 2,.move .right)
 | 2=>some (4,.write (some false))
 | 3=>some (4,.write (some true))
 | 4=>some (8,.move .left)
 | 5=>some (6,.write none)
 | 6=>some (7,.move .right)
 | 8=>some (1,.move .left)
 | 9=>if a.isSome then some (9,.move .left) else some (7,.move .right)
 | _=>none
private theorem pull(z b:Bool)(l r:Word):
  run (pop z) (R 8 l (b::r)) (R 7 [] (l.reverse++r)) (4*l.length+4):=by
 induction l generalizing b r with
 | nil=>
  have he:ListBlank.mk [none]=ListBlank.mk ([]:List (Option Bool)):=
   Quotient.sound (show BlankRel [none] ([]:List (Option Bool)) from Or.inr ⟨1,rfl⟩)
  have h₀:run (pop z) (R 8 [] (b::r)) (L 1 [] (b::r)) 1:=moveL _ _ rfl
  have h₁:run (pop z) (L 1 [] (b::r)) (R 5 [] (b::r)) 1:=moveR _ _ rfl
  have h₂:run (pop z) (R 5 [] (b::r)) (R 7 [] r) 2:=by
   change some (⟨7,Tape.mk' (ListBlank.mk [none]) (ListBlank.mk (r.map some))⟩:Cfg 9)=_
   rw[he]
   rfl
  exact chain (i:=2) (j:=2) (chain (i:=1) (j:=1) h₀ h₁) h₂
 | cons a l ih=>
  have h:run (pop z) (R 8 (a::l) (b::r)) (R 8 l (a::a::r)) 4:=by
   cases a <;> rfl
  rw[reverse_cons,append_assoc,singleton_append,length_cons,
   show 4*(l.length+1)+4=4+(4*l.length+4) by omega]
  exact chain h (ih a (a::r))
private theorem pop_run(z b:Bool)(p r:Word)(h:z=false∨b=true):
  run (pop z) (R 0 p.reverse (b::r)) (R 7 [] (p++r)) (4*p.length+4):=by
 have e:tick (pop z) (some (R 0 p.reverse (b::r)))=
   tick (pop z) (some (R 8 p.reverse (b::r))):=by
  rcases h with rfl | rfl
  ·rfl
  ·cases z <;> rfl
 have hr:=pull z b p.reverse r
 rw[reverse_reverse,length_reverse] at hr
 unfold run at hr ⊢
 rw[Function.iterate_succ_apply] at hr ⊢
 rw[e,hr]
private theorem back(l r:Word):
  run (pop true) (L 9 l r) (R 7 [] (l.reverse++r)) (l.length+1):=by
 induction l generalizing r with
 | nil=>exact moveR _ _ rfl
 | cons b l ih=>
  have h:run (pop true) (L 9 (b::l) r) (L 9 l (b::r)) 1:=rfl
  rw[reverse_cons,append_assoc,singleton_append,
   length_cons,show l.length+1+1=1+(l.length+1) by omega]
  exact chain h (ih (b::r))
private theorem keep_run(p r:Word):
  run (pop true) (R 0 p.reverse (false::r)) (R 7 [] (p++false::r)) (p.length+2):=by
 have h:run (pop true) (R 0 p.reverse (false::r)) (L 9 p.reverse (false::r)) 1:=
  moveL _ _ rfl
 have h':=back p.reverse (false::r)
 rw[reverse_reverse,length_reverse] at h'
 rw[show p.length+2=1+(p.length+1) by omega]
 exact chain h h'
end Reg
namespace Reg
open BindTM
private theorem insert_clean(i:ℕ)(xs:List ℕ)(hx:xs.length=i)(b:Bool)(r:Word):
  Clean (seek i (push b)) (xs.flatMap field++r) (xs.flatMap field++b::r)
   (3*((xs.flatMap field++r).length+1)^1):=by
 refine seek_clean i (push b) xs hx r _ _ _ _ (push_run b (xs.flatMap field) r) rfl rfl ?_
 rw[pow_one,length_append]
 omega
private theorem delete_clean(i:ℕ)(xs:List ℕ)(hx:xs.length=i)(b:Bool)(r:Word):
  Clean (seek i (pop false)) (xs.flatMap field++b::r) (xs.flatMap field++r)
   (5*((xs.flatMap field++b::r).length+1)^1):=by
 refine seek_clean i (pop false) xs hx (b::r) _ _ _ _
  (pop_run false b (xs.flatMap field) r (Or.inl rfl)) rfl rfl ?_
 rw[pow_one,length_append]
 omega
private theorem dec_clean(i:ℕ)(xs:List ℕ)(hx:xs.length=i)(m:ℕ)(r:Word):
  Clean (seek i (pop true)) (xs.flatMap field++(field m++r))
   (xs.flatMap field++(field (m-1)++r))
   (5*((xs.flatMap field++(field m++r)).length+1)^1):=by
 rw[pow_one,length_append]
 cases m with
 | zero=>
  refine seek_clean i (pop true) xs hx (false::r) _ _ _ _
   (keep_run (xs.flatMap field) r) rfl rfl ?_
  omega
 | succ m=>
  have he:field (m+1)=true::field m:=by rw[field,List.replicate_succ]; rfl
  rw[he,cons_append,Nat.add_sub_cancel]
  refine seek_clean i (pop true) xs hx (true::(field m++r)) _ _ _ _
   (pop_run true true (xs.flatMap field) (field m++r) (Or.inr rfl)) rfl rfl ?_
  omega
variable {ι:Type}
private theorem insAt(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (b:Bool) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++r j)
   (fun j=>(xs j).flatMap field++b::r j):=
 ⟨i+5,seek i (push b),3,1,fun j=>insert_clean i (xs j) (hx j) b (r j)⟩
private theorem delAt(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (b:ι→Bool) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++b j::r j)
   (fun j=>(xs j).flatMap field++r j):=
 ⟨i+9,seek i (pop false),5,1,fun j=>delete_clean i (xs j) (hx j) (b j) (r j)⟩
private theorem incr(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++(field (m j)++r j))
   (fun j=>(xs j).flatMap field++(field (m j+1)++r j)):=by
 simpa only[field,List.replicate_succ,cons_append] using
  insAt i xs hx true (fun j=>field (m j)++r j)
private theorem decr(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++(field (m j)++r j))
   (fun j=>(xs j).flatMap field++(field (m j-1)++r j)):=
 ⟨i+9,seek i (pop true),5,1,fun j=>dec_clean i (xs j) (hx j) (m j) (r j)⟩
end Reg
namespace LoopTM
open BindTM
private def loop{s:ℕ} (M:Machine s):Machine (s+1):=fun q a=>
 Fin.cases
  (if a=some true then some ((0:Fin (s+1)).succ,.write a) else none)
  (fun r=>
   match M r a with
   | some (j,u)=>some (j.succ,u)
   | none=>some (0,.write a)) q
private def start(s:ℕ) (x:Word):Cfg (s+1):=TM0.init (x.map some)
private theorem guard_false{s:ℕ}(M:Machine s)(x:Word)(h:x.head?≠some true):
  TM0.step (loop M) (start s x)=none:=by
 cases x with
 | nil=>rfl
 | cons b x=>
  cases b with
  | false=>rfl
  | true=>exact (h rfl).elim
private theorem enter{s:ℕ}(M:Machine s)(x:Word)(h:x.head?=some true):
  tick (loop M) (some (start s x))=
   some (liftC Fin.succ (TM0.init (x.map some):Cfg s)):=by
 cases x with
 | nil=>cases h
 | cons b x=>
  cases b with
  | false=>cases h
  | true=>rfl
private theorem same_step{s:ℕ}(M:Machine s) (q a j u)(h:M q a=some (j,u)):
  loop M q.succ a=some (j.succ,u):=by
 simp[loop,h]
private theorem return_to_guard{s:ℕ}(M:Machine s)(z:Cfg s)(y:Word)
  (hh:TM0.step M z=none) (hy:z.Tape=Tape.mk₁ (y.map some)):
  tick (loop M) (some (liftC Fin.succ z))=some (start s y):=by
 have hm:M z.q z.Tape.head=none:=by
  simpa only[TM0.step,Option.map_eq_none_iff] using hh
 have h:loop M z.q.succ z.Tape.head=some (0,.write z.Tape.head):=by
  simp[loop,hm]
 change (loop M z.q.succ z.Tape.head).map _=_
 rw[h]
 change some (⟨0,z.Tape.write z.Tape.head⟩:Cfg (s+1))=_
 rw[Tape.write_self,hy]
 rfl
private theorem one_round{s:ℕ}(M:Machine s)(x y:Word)(t:ℕ)
  (go:x.head?=some true) (body:Clean M x y t):
  ∃k,k≤t∧(tick (loop M))^[k+2] (some (start s x))=some (start s y):=by
 obtain ⟨k,z,hk,he,hh,hy⟩:=body
 have run:=sim M (loop M) Fin.succ (same_step M) (TM0.init (x.map some)) z k he
 refine ⟨k,hk,?_⟩
 rw[Function.iterate_succ_apply',Function.iterate_succ_apply _ k,
  enter M x go,run,return_to_guard M z y hh hy]
private theorem traverse{s:ℕ}(M:Machine s)(x:ℕ→Word)(t:ℕ→ℕ)(k:ℕ)
  (go:∀i<k,(x i).head?=some true)
  (body:∀i<k,Clean M (x i) (x (i+1)) (t i)):
  ∃m,m≤∑ i∈Finset.range k,(t i+2)∧
   (tick (loop M))^[m] (some (start s (x 0)))=some (start s (x k)):=by
 induction k with
 | zero=>exact ⟨0,Nat.zero_le _,rfl⟩
 | succ k ih=>
  obtain ⟨m,hm,run⟩:=ih (fun i hi=>go i (by omega)) (fun i hi=>body i (by omega))
  obtain ⟨l,hl,r⟩:=one_round M (x k) (x (k+1)) (t k) (go k (by omega)) (body k (by omega))
  refine ⟨l+2+m,?_,?_⟩
  ·rw[Finset.sum_range_succ]
   omega
  ·rw[Function.iterate_add_apply,run,r]
private theorem trajectory_sum{s:ℕ}(M:Machine s)(x:ℕ→Word)(t:ℕ→ℕ)(k:ℕ)
  (go:∀i<k,(x i).head?=some true)
  (stop:(x k).head?≠some true)
  (body:∀i<k,Clean M (x i) (x (i+1)) (t i)):
  Clean (loop M) (x 0) (x k) (∑ i∈Finset.range k,(t i+2)):=by
 obtain ⟨m,hm,run⟩:=traverse M x t k go body
 exact ⟨m,start s (x k),hm,run,guard_false M (x k) stop,rfl⟩
private theorem trajectory{s:ℕ}(M:Machine s)(x:ℕ→Word)(k t:ℕ)
  (go:∀i<k,(x i).head?=some true)
  (stop:(x k).head?≠some true)
  (body:∀i<k,Clean M (x i) (x (i+1)) t):
  Clean (loop M) (x 0) (x k) (k*(t+2)):=by
 simpa only[Finset.sum_const,Finset.card_range,smul_eq_mul]
  using trajectory_sum M x (fun _=>t) k go stop body
private theorem monoC{s:ℕ}{M:Machine s}{x y:Word}{t t':ℕ}
  (h:Clean M x y t) (ht:t≤t'):Clean M x y t':=by
 obtain ⟨k,z,hk,he,hh,hy⟩:=h
 exact ⟨k,z,le_trans hk ht,he,hh,hy⟩
private theorem poly_trajectory{ι:Type}{s:ℕ}(M:Machine s)(x:ι→ℕ→Word)
  (k:ι→ℕ) (c d a p:ℕ)
  (go:∀i,∀j<k i,(x i j).head?=some true)
  (stop:∀i,(x i (k i)).head?≠some true)
  (count:∀i,k i≤c*((x i 0).length+1)^d)
  (body:∀i,∀j<k i,Clean M (x i j) (x i (j+1)) (a*((x i 0).length+1)^p)):
  PC (fun i=>x i 0) (fun i=>x i (k i)):=by
 refine ⟨s+1,loop M,c*(a+2),d+p,fun i=>?_⟩
 apply monoC (trajectory M (x i) (k i) _ (go i) (stop i) (body i))
 let n:=(x i 0).length+1
 have hp:1≤n^p:=Nat.one_le_pow _ _ (Nat.succ_pos _)
 have ht:a*n^p+2≤(a+2)*n^p:=by rw[Nat.add_mul]; omega
 calc
  _≤c*n^d*((a+2)*n^p):=Nat.mul_le_mul (count i) ht
  _=c*(a+2)*n^(d+p):=by rw[pow_add]; ring
private abbrev Edge{ι:Type} (k:ι→ℕ):={e:ι×ℕ // e.2<k e.1}
private theorem iteratePC{ι:Type}(x:ι→ℕ→Word)(k:ι→ℕ)
  (go:∀i,∀j<k i,(x i j).head?=some true)
  (stop:∀i,(x i (k i)).head?≠some true)
  (count:∃c d:ℕ,∀i,k i≤c*((x i 0).length+1)^d)
  (width:∃b q:ℕ,∀i,∀j<k i,(x i j).length+1≤b*((x i 0).length+1)^q)
  (body:PC (fun e:Edge k=>x e.val.1 e.val.2)
    (fun e:Edge k=>x e.val.1 (e.val.2+1))):
  PC (fun i=>x i 0) (fun i=>x i (k i)):=by
 obtain ⟨c,d,hcount⟩:=count
 obtain ⟨b,q,hwidth⟩:=width
 obtain ⟨s,M,a,p,hrun⟩:=body
 apply poly_trajectory M x k c d (a*b^p) (q*p) go stop hcount
 intro i j hj
 apply monoC (hrun ⟨(i,j),hj⟩)
 calc
  _≤a*(b*((x i 0).length+1)^q)^p:=
   Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hwidth i j hj) p)
  _=a*b^p*((x i 0).length+1)^(q*p):=by rw[mul_pow,pow_mul,mul_assoc]
end LoopTM
namespace CondTM
open BindTM
private def yes{s:ℕ} (r:ℕ) (q:Fin (s+1)):Fin (s+r+2+1):=⟨1+q.val,by omega⟩
private def no(s:ℕ) {r:ℕ} (q:Fin (r+1)):Fin (s+r+2+1):=⟨s+2+q.val,by omega⟩
private def branch{s r:ℕ} (M:Machine s) (N:Machine r):Machine (s+r+2):=fun q a=>
 if ha:q.val=0 then
  if a=some true then some (yes r (0:Fin (s+1)),.write a)
  else some (no s (0:Fin (r+1)),.write a)
 else if hb:q.val<s+2 then
  (M ⟨q.val-1,by omega⟩ a).map (fun u=>(yes r u.1,u.2))
 else (N ⟨q.val-(s+2),by omega⟩ a).map (fun u=>(no s u.1,u.2))
private theorem on_yes{s r:ℕ}(M:Machine s)(N:Machine r)(q:Fin (s+1))(a:Option Bool):
  branch M N (yes r q) a=(M q a).map (fun u=>(yes r u.1,u.2)):=by
 have ha:(yes r q).val≠0:=by simp only[yes]; omega
 have hb:(yes r q).val<s+2:=by simp only[yes]; omega
 simp only[branch,dite_eq_right ha,dite_eq_left hb]
 have hq:(⟨(yes r q).val-1,by simp only[yes]; omega⟩:Fin (s+1))=q:=by
  apply Fin.ext
  simp[yes]
 rw[hq]
private theorem on_no{s r:ℕ}(M:Machine s)(N:Machine r)(q:Fin (r+1))(a:Option Bool):
  branch M N (no s q) a=(N q a).map (fun u=>(no s u.1,u.2)):=by
 have ha:(no s q).val≠0:=by simp only[no]; omega
 have hb:¬(no s q).val<s+2:=by simp only[no]; omega
 simp only[branch,dite_eq_right ha,dite_eq_right hb]
 have hq:(⟨(no s q).val-(s+2),by simp only[no]; omega⟩:Fin (r+1))=q:=by
  apply Fin.ext
  simp[no]
 rw[hq]
private theorem dispatch{s n:ℕ}(M:Machine s)(P:Machine n)(f:Fin (s+1)→Fin (n+1))
  (x y:Word) (t:ℕ)
  (start:P 0 (Tape.mk₁ (x.map some)).head=
   some (f 0,.write (Tape.mk₁ (x.map some)).head))
  (next:∀q a,P (f q) a=(M q a).map (fun u=>(f u.1,u.2)))
  (run:Clean M x y t):Clean P x y (t+1):=by
 obtain ⟨k,z,hk,he,hh,hy⟩:=run
 have h0:tick P (some (TM0.init (x.map some)))=
   some (liftC f (TM0.init (x.map some):Cfg s)):=by
  change (P 0 (Tape.mk₁ (x.map some)).head).map _=_
  rw[start]
  change some (⟨f 0,(Tape.mk₁ (x.map some)).write (Tape.mk₁ (x.map some)).head⟩:Cfg n)=_
  rw[Tape.write_self]
  rfl
 have h1:=sim M P f (by
  intro q c j u h
  rw[next,h]
  rfl) (TM0.init (x.map some)) z k he
 refine ⟨k+1,liftC f z,by omega,?_,?_,hy⟩
 ·rw[Function.iterate_succ_apply,h0,h1]
 ·have hz:M z.q z.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hh
  change (P (f z.q) z.Tape.head).map _=none
  rw[next,hz]
  rfl
private theorem pad_time(n a b p q:ℕ)(hab:a≤b)(hpq:p≤q):
  a*(n+1)^p+1≤(b+1)*(n+1)^q:=by
 have h1:=Nat.mul_le_mul hab (Nat.pow_le_pow_right (Nat.succ_pos n) hpq)
 have h2:=Nat.one_le_pow q (n+1) (Nat.succ_pos n)
 rw[Nat.add_mul,one_mul]
 exact Nat.add_le_add h1 h2
private theorem by_head{ι:Type}(x y:ι→Word)
  (ht:PC (fun i:{i // (x i).head?=some true}=>x i.val) (fun i=>y i.val))
  (hf:PC (fun i:{i // (x i).head?≠some true}=>x i.val) (fun i=>y i.val)):
  PC x y:=by
 obtain ⟨s,M,a,p,yesRun⟩:=ht
 obtain ⟨r,N,b,q,noRun⟩:=hf
 refine ⟨s+r+2,branch M N,a+b+1,p+q,fun i=>?_⟩
 by_cases h:(x i).head?=some true
 ·apply LoopTM.monoC _ (pad_time (x i).length a (a+b) p (p+q)
   (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  apply dispatch M (branch M N) (yes r) _ _ _ _ (on_yes M N) (yesRun ⟨i,h⟩)
  have he:(Tape.mk₁ ((x i).map some)).head=some true:=by
   generalize x i=w at*
   cases w with
   | nil=>cases h
   | cons bit w=>exact h
  rw[he]
  rfl
 ·apply LoopTM.monoC _ (pad_time (x i).length b (a+b) q (p+q)
   (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  apply dispatch N (branch M N) (no s) _ _ _ _ (on_no M N) (noRun ⟨i,h⟩)
  have he:(Tape.mk₁ ((x i).map some)).head≠some true:=by
   generalize x i=w at*
   cases w with
   | nil=>exact h
   | cons bit w=>exact h
  simp only[branch,Fin.val_zero,dite_eq_left (rfl:(0:ℕ)=0),ite_eq_right he]
private def strip:Machine 2:=fun q _=>
 match q.val with
 | 0=>some (1,.write none)
 | 1=>some (2,.move .right)
 | _=>none
private theorem remove_flag{ι:Type}(b:ι→Bool)(x:ι→Word):
  PC (fun i=>b i::x i) x:=by
 refine ⟨2,strip,2,0,fun i=>?_⟩
 let z:Cfg 2:=⟨2,Tape.mk₂ [none] ((x i).map some)⟩
 refine ⟨2,z,by simp,rfl,rfl,?_⟩
 have hb:ListBlank.mk ([none]:List (Option Bool))=ListBlank.mk []:=
  ListBlank.cons_head_tail (ListBlank.mk [])
 change Tape.mk' (ListBlank.mk [none]) (ListBlank.mk ((x i).map some))=_
 rw[hb]
 rfl
private theorem restrict{ι κ:Type}{x y:ι→Word}(h:PC x y)(f:κ→ι):
  PC (fun i=>x (f i)) (fun i=>y (f i)):=by
 obtain ⟨s,M,c,p,run⟩:=h
 exact ⟨s,M,c,p,fun i=>run (f i)⟩
end CondTM
namespace LoopTM
open BindTM CondTM
private abbrev Reach{ι:Type} (k:ι→ℕ):={e:ι×ℕ // e.2≤k e.1}
private theorem guardPC{ι:Type}(x:ι→ℕ→Word)(k:ι→ℕ)(guard:ι→ℕ→Bool)
  (go:∀i,∀j<k i,guard i j=true) (stop:∀i,guard i (k i)=false)
  (count:∃c d:ℕ,∀i,k i≤c*((x i 0).length+1)^d)
  (width:∃b q:ℕ,∀i,∀j<k i,(x i j).length+1≤b*((x i 0).length+1)^q)
  (body:PC (fun e:Edge k=>x e.val.1 e.val.2)
    (fun e:Edge k=>x e.val.1 (e.val.2+1)))
  (checker:PC (fun e:Reach k=>x e.val.1 e.val.2)
    (fun e=>guard e.val.1 e.val.2::x e.val.1 e.val.2)):
  PC (fun i=>x i 0) (fun i=>x i (k i)):=by
 let y (i:ι) (j:ℕ):Word:=guard i j::x i j
 have init:PC (fun i=>x i 0) (fun i=>y i 0):=
  CondTM.restrict checker (fun i=>⟨(i,0),Nat.zero_le _⟩)
 have iter:PC (fun e:Edge k=>y e.val.1 e.val.2)
   (fun e=>y e.val.1 (e.val.2+1)):=
  seqC
   (remove_flag (fun e:Edge k=>guard e.val.1 e.val.2) (fun e=>x e.val.1 e.val.2))
   (seqC body (CondTM.restrict checker
    (fun e:Edge k=>⟨(e.val.1,e.val.2+1),e.property⟩)))
 have done:PC (fun i=>y i (k i)) (fun i=>x i (k i)):=
  remove_flag (fun i=>guard i (k i)) (fun i=>x i (k i))
 refine seqC init (seqC ?_ done)
 apply iteratePC y k _ _ _ _ iter
 ·intro i j hj
  simp[y,go i j hj]
 ·intro i
  simp[y,stop i]
 ·obtain ⟨c,d,hc⟩:=count
  refine ⟨c,d,fun i=>le_trans (hc i) ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp[y]) _)
 ·obtain ⟨b,q,hb⟩:=width
  refine ⟨b+1,q,fun i j hj=>?_⟩
  rw[show (y i j).length=(x i j).length+1 from rfl]
  exact le_trans (Nat.succ_le_succ (hb i j hj))
   (le_trans (pad_time _ b b q q le_rfl le_rfl)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp[y]) _)))
end LoopTM
namespace CondTM
open BindTM Reg
private def remember(b:Bool):Fin 4:=if b then 2 else 1
private def readback:Machine 3:=fun q a=>
 match q.val with
 | 0=>some (remember (a.getD false),.move .left)
 | 1=>if a.isSome then some (1,.move .left) else some (3,.write (some false))
 | 2=>if a.isSome then some (2,.move .left) else some (3,.write (some true))
 | _=>none
private theorem remember_left(b:Bool)(l r:Word):
  run readback (L (remember b) l r) (R 3 [] (b::(l.reverse++r))) (l.length+1):=by
 induction l generalizing r with
 | nil=>cases b <;> rfl
 | cons v l ih=>
  have h:run readback (L (remember b) (v::l) r) (L (remember b) l (v::r)) 1:=by
   cases b <;> rfl
  simpa only[reverse_cons,append_assoc,singleton_append,length_cons,
   Nat.one_add] using Reg.chain h (ih (v::r))
private theorem readback_run(l r:Word):
  run readback (R 0 l.reverse r) (R 3 [] (r.headD false::(l++r))) (l.length+2):=by
 have h:run readback (R 0 l.reverse r) (L (remember (r.headD false)) l.reverse r) 1:=by
  apply Reg.moveL
  cases r <;> rfl
 have g:=remember_left (r.headD false) l.reverse r
 rw[reverse_reverse,length_reverse] at g
 rw[show l.length+2=1+(l.length+1) by omega]
 exact Reg.chain h g
private theorem peek{ι:Type}(k:ℕ)(l:ι→List ℕ)(rest:ι→Word)
  (hlen:∀i,(l i).length=k):
  PC (fun i=>(l i).flatMap field++rest i)
   (fun i=>(rest i).headD false::((l i).flatMap field++rest i)):=by
 refine ⟨k+3,seek k readback,2,1,fun i=>?_⟩
 apply seek_clean k readback (l i) (hlen i) (rest i) _ _ _ _
  (readback_run ((l i).flatMap field) (rest i)) rfl rfl
 rw[length_append,pow_one]
 omega
end CondTM
namespace Reg
open BindTM LoopTM
variable {ι:Type}
private def layout(p:Word) (a b c:ℕ) (r:Word):Word:=
 field a++(field b++(p++(field c++r)))
private theorem drain_step(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (a c:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) (a j) (a j) (c j) (r j))
   (fun j=>layout ((xs j).flatMap field) (a j+1) (a j+1) (c j-1) (r j)):=by
 have h₀:=decr (i+2) (fun j=>a j::a j::xs j)
  (by intro j; simp[hx]) c r
 have h₁:=incr 1 (fun j=>[a j]) (fun _=>rfl) a
  (fun j=>(xs j).flatMap field++(field (c j-1)++r j))
 have h₂:=incr 0 (fun _=>[]) (fun _=>rfl) a
  (fun j=>field (a j+1)++((xs j).flatMap field++(field (c j-1)++r j)))
 simp only[flatMap_cons,flatMap_nil,append_nil,nil_append,
  append_assoc] at h₀ h₁ h₂
 exact seqC (seqC h₀ h₁) h₂
private theorem refill_step(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (a b c:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) (a j) (b j) (c j) (r j))
   (fun j=>layout ((xs j).flatMap field) (a j-1) (b j) (c j+1) (r j)):=by
 have h₀:=incr (i+2) (fun j=>a j::b j::xs j)
  (by intro j; simp[hx]) c r
 have h₁:=decr 0 (fun _=>[]) (fun _=>rfl) a
  (fun j=>field (b j)++((xs j).flatMap field++(field (c j+1)++r j)))
 simp only[flatMap_cons,flatMap_nil,nil_append,append_assoc] at h₀ h₁
 exact seqC h₀ h₁
private def drain(p r:Word) (m j:ℕ):Word:=layout p j j (m-j) r
private def refill(p r:Word) (m j:ℕ):Word:=layout p (m-j) m j r
private theorem drain_body(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun e:Edge m=>drain ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) e.val.2)
   (fun e=>drain ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) (e.val.2+1)):=by
 simpa only[drain,Nat.sub_sub] using
  drain_step i (fun e:Edge m=>xs e.val.1) (fun e=>hx e.val.1)
   (fun e=>e.val.2) (fun e=>m e.val.1-e.val.2) (fun e=>r e.val.1)
private theorem refill_body(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun e:Edge m=>refill ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) e.val.2)
   (fun e=>refill ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) (e.val.2+1)):=by
 simpa only[refill,Nat.sub_sub] using
  refill_step i (fun e:Edge m=>xs e.val.1) (fun e=>hx e.val.1)
   (fun e=>m e.val.1-e.val.2) (fun e=>m e.val.1) (fun e=>e.val.2) (fun e=>r e.val.1)
private theorem posFld(n:ℕ)(hn:0<n)(r:Word):
  (field n++r).head?=some true:=by
 cases n with
 | zero=>omega
 | succ n=>rw[field,List.replicate_succ]; rfl
private theorem restore(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) (m j) (m j) 0 (r j))
   (fun j=>layout ((xs j).flatMap field) 0 (m j) (m j) (r j)):=by
 have h:PC
   (fun j=>refill ((xs j).flatMap field) (r j) (m j) 0)
   (fun j=>refill ((xs j).flatMap field) (r j) (m j) (m j)):=by
  refine iteratePC (fun j=>refill ((xs j).flatMap field) (r j) (m j)) m
   ?_ ?_ ?_ ?_ (refill_body i xs hx m r)
  ·intro j t ht
   exact posFld (m j-t) (by omega) _
  ·intro j
   simp only[refill,layout,Nat.sub_self]
   exact fun h=>Bool.false_ne_true (Option.some.inj h)
  ·refine ⟨1,1,fun j=>?_⟩
   simp only[refill,layout,field,length_append,length_replicate,one_mul,pow_one]
   omega
  ·refine ⟨1,1,fun j t ht=>?_⟩
   simp only[refill,layout,field,length_append,length_replicate,one_mul,pow_one]
   omega
 simpa only[refill,Nat.sub_zero,Nat.sub_self] using h
end Reg
namespace Reg
open BindTM LoopTM
variable {ι:Type}
private theorem duplicate(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) 0 0 (m j) (r j))
   (fun j=>layout ((xs j).flatMap field) (m j) (m j) 0 (r j)):=by
 let guard (j:ι) (t:ℕ):=(field (m j-t)++r j).headD false
 have h:PC
   (fun j=>drain ((xs j).flatMap field) (r j) (m j) 0)
   (fun j=>drain ((xs j).flatMap field) (r j) (m j) (m j)):=by
  refine guardPC (fun j=>drain ((xs j).flatMap field) (r j) (m j)) m guard
   ?_ ?_ ?_ ?_ (drain_body i xs hx m r) ?_
  ·intro j t ht
   have hp:=posFld (m j-t) (by omega) (r j)
   unfold guard
   revert hp
   cases (field (m j-t)++r j) <;> simp
  ·intro j
   simp only[guard,Nat.sub_self]
   rfl
  ·refine ⟨1,1,fun j=>?_⟩
   simp only[drain,layout,field,length_append,length_replicate,one_mul,pow_one]
   omega
  ·refine ⟨2,1,fun j t ht=>?_⟩
   simp only[drain,layout,field,length_append,length_replicate,pow_one]
   omega
  ·simpa only[drain,layout,guard,flatMap_cons,append_assoc] using
    CondTM.peek (i+2) (fun e:Reach m=>e.val.2::e.val.2::xs e.val.1)
     (fun e=>field (m e.val.1-e.val.2)++r e.val.1)
     (by intro e; simp[hx])
 simpa only[drain,Nat.sub_zero,Nat.sub_self] using h
private theorem copy(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++(field (m j)++r j))
   (fun j=>field (m j)++((xs j).flatMap field++(field (m j)++r j))):=by
 let x (j:ι):=(xs j).flatMap field++(field (m j)++r j)
 have setup:PC x (fun j=>layout ((xs j).flatMap field) 0 0 (m j) (r j)):=
  seqC (insAt 0 (fun _=>[]) (fun _=>rfl) false x)
   (insAt 0 (fun _=>[]) (fun _=>rfl) false (fun j=>false::x j))
 have finish:=CondTM.remove_flag (fun _=>false) (fun j=>field (m j)++x j)
 exact seqC setup (seqC (duplicate i xs hx m r)
  (seqC (restore i xs hx m r) finish))
end Reg
namespace Lang
open BindTM
variable {ι:Type}
private def enc(v:Env) (w:Word):Word:=v.flatMap field++w
private structure Frame(v r:ι→Env)(d:ℕ):Prop where
 size:∀i,(r i).length=d
 lookup:∀j,∃k:ℕ,∀i,read j (v i)=read k (r i)
 width:∀i,((v i).flatMap field).length≤((r i).flatMap field).length
private def Eval(f:Env→ℕ):Prop:=
 ∀{ι:Type} {v r:ι→Env} {d:ℕ},Frame v r d→∀w:ι→Word,
  PC (fun i=>enc (r i) (w i))
   (fun i=>field (f (v i))++enc (r i) (w i))
private def Writes(g:Env→Word):Prop:=
 ∀{ι:Type} {v r:ι→Env} {d:ℕ},Frame v r d→∀w:ι→Word,
  PC (fun i=>enc (r i) (w i))
   (fun i=>enc (r i) (g (v i)++w i))
private theorem Frame.pre{v r:ι→Env} {d}(h:Frame v r d)(m:ι→ℕ):
  Frame v (fun i=>m i::r i) (d+1):=by
 refine ⟨fun i=>by simp[h.size],fun j=>?_,fun i=>?_⟩
 ·obtain ⟨k,hk⟩:=h.lookup j
  exact ⟨k+1,hk⟩
 ·simp only[flatMap_cons,length_append]
  exact (h.width i).trans (Nat.le_add_left _ _)
private theorem Frame.extend{v r:ι→Env} {d}(h:Frame v r d)(m:ι→ℕ):
  Frame (fun i=>m i::v i) (fun i=>m i::r i) (d+1):=by
 refine ⟨(h.pre m).size,fun j=>?_,fun i=>?_⟩
 ·cases j with
  | zero=>exact ⟨0,fun i=>rfl⟩
  | succ j=>exact (h.pre m).lookup j
 ·simp only[flatMap_cons,length_append]
  exact Nat.add_le_add_left (h.width i) _
private theorem Frame.pull{v r:ι→Env} {d}(h:Frame v r d){J:Type}(p:J→ι):
  Frame (v∘p) (r∘p) d:=by
 refine ⟨fun j=>h.size (p j),fun i=>?_,fun j=>h.width (p j)⟩
 obtain ⟨k,hk⟩:=h.lookup i
 exact ⟨k,fun j=>hk (p j)⟩
end Lang
namespace Lang
open BindTM LoopTM
variable {ι:Type}
private theorem markLen(m:ℕ):(field m).length=m+1:=by simp[field]
private theorem pushConst(n:ℕ)(w:ι→Word):
  PC w (fun i=>field n++w i):=by
 simpa only[append_nil] using CG.clean_wrap w (field n) []
private theorem down1(n:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (n i)++w i) (fun i=>field (n i-1)++w i):=
 Reg.decr 0 (fun _=>[]) (fun _=>rfl) n w
private theorem countDn(k:ι→ℕ)(r:ι→ℕ→Word)
  (width:∃b q:ℕ,∀i,∀j<k i,(r i j).length≤b*(k i+(r i 0).length+1)^q)
  (step:PC (fun e:Edge k=>field (k e.val.1-e.val.2)++r e.val.1 e.val.2)
    (fun e=>field (k e.val.1-e.val.2)++r e.val.1 (e.val.2+1))):
  PC (fun i=>field (k i)++r i 0) (fun i=>r i (k i)):=by
 let x:=fun i j=>field (k i-j)++r i j
 have run:PC (fun i=>x i 0) (fun i=>x i (k i)):=by
  apply iteratePC x k
  ·intro i j hj
   have e:k i-j=(k i-(j+1))+1:=by omega
   simp[x,e,field,List.replicate_succ]
  ·intro i
   simp[x,field]
  ·refine ⟨1,1,fun i=>?_⟩
   simp only[x,length_append,markLen,pow_one,one_mul]
   omega
  ·obtain ⟨b,q,h⟩:=width
   refine ⟨b+1,max q 1,fun i j hj=>?_⟩
   simp only[x,length_append,markLen,Nat.sub_zero]
   have pos:1≤k i+1+(r i 0).length+1:=by omega
   have h1:=Nat.mul_le_mul_left b
    (Nat.pow_le_pow_left (show k i+(r i 0).length+1≤k i+1+(r i 0).length+1 by omega) q)
   have h2:=Nat.mul_le_mul_left b (Nat.pow_le_pow_right pos (le_max_left q 1))
   have h3:=Nat.pow_le_pow_right pos (le_max_right q 1)
   rw[pow_one] at h3
   rw[Nat.add_mul,one_mul]
   have h4:=h i j hj
   omega
  ·simpa only[x,Nat.sub_sub] using (seqC step
    (down1 (fun e:Edge k=>k e.val.1-e.val.2)
     (fun e=>r e.val.1 (e.val.2+1))))
 simp only[x,Nat.sub_self,Nat.sub_zero] at run
 exact seqC run (Reg.delAt 0 (fun _=>[]) (fun _=>rfl)
  (fun _=>false) (fun i=>r i (k i)))
private theorem ignoreStep(x:ι→Word):PC x x:=by
 simpa using CG.clean_wrap x [] []
private theorem wipe(k:ι→ℕ) (x:ι→Word):PC (fun i=>field (k i)++x i) x:=by
 apply countDn k (fun i _=>x i)
 ·exact ⟨1,1,fun i j _=>by rw[pow_one,one_mul];omega⟩
 ·exact ignoreStep _
end Lang
namespace Lang
open BindTM LoopTM
variable {ι:Type}
private theorem loadReg(j:ℕ):Eval (read j):=by
 intro ι v r d h w
 obtain ⟨k,hk⟩:=h.lookup j
 simp only[hk]
 by_cases p:k<d
 ·have lt (i:ι):k<(r i).length:=by rw[h.size]; exact p
  have len (i:ι):((r i).take k).length=k:=by
   rw[List.length_take,min_eq_left (lt i).le]
  have e (i:ι):enc (r i) (w i)=
    ((r i).take k).flatMap field++
     (field (read k (r i))++enc ((r i).drop (k+1)) (w i)):=by
   have e':=List.take_append_drop k (r i)
   rw[List.drop_eq_getElem_cons (lt i)] at e'
   have E:=congrArg (fun t=>enc t (w i)) e'.symm
   simpa only[enc,List.flatMap_append,flatMap_cons,append_assoc,read,
    List.getElem?_eq_getElem (lt i),Option.getD_some] using E
  simp only[e]
  exact Reg.copy k (fun i=>(r i).take k) len (fun i=>read k (r i))
   (fun i=>enc ((r i).drop (k+1)) (w i))
 ·have e (i:ι):read k (r i)=0:=by
   have l:(r i).length≤k:=by rw[h.size];omega
   simp[read,List.getElem?_eq_none l]
  simp only[e]
  exact pushConst 0 _
private theorem sumPair(a b:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (a i+b i)++w i):=by
 apply countDn b (fun i j=>field (a i+j)++w i)
 ·refine ⟨1,1,fun i j hj=>?_⟩
  simp only[length_append,markLen,pow_one,one_mul]
  omega
 ·simpa only[flatMap_cons,flatMap_nil,append_nil,Nat.add_assoc] using
   Reg.incr 1 (fun e:Edge b=>[b e.val.1-e.val.2]) (fun _=>rfl)
    (fun e=>a e.val.1+e.val.2) (fun e=>w e.val.1)
private theorem diffPair(a b:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (a i-b i)++w i):=by
 apply countDn b (fun i j=>field (a i-j)++w i)
 ·refine ⟨1,1,fun i j _=>?_⟩
  simp only[length_append,markLen,pow_one,one_mul]
  omega
 ·simpa only[flatMap_cons,flatMap_nil,append_nil,Nat.sub_sub] using
   Reg.decr 1 (fun e:Edge b=>[b e.val.1-e.val.2]) (fun _=>rfl)
    (fun e=>a e.val.1-e.val.2) (fun e=>w e.val.1)
private theorem Eval.bin{f g}(h:Eval f)(q:Eval g)(op:ℕ→ℕ→ℕ)
  (two:∀{J:Type} (a b:J→ℕ) (w:J→Word),
   PC (fun i=>field (b i)++(field (a i)++w i))
    (fun i=>field (op (a i) (b i))++w i)):
  Eval (fun v=>op (f v) (g v)):=by
 intro ι v r d t w
 let a:=fun i=>f (v i)
 let b:=fun i=>g (v i)
 have hq:=q (t.pre a) w
 simp only[enc,flatMap_cons,append_assoc] at hq
 exact seqC (seqC (h t w) hq) (two a b (fun i=>enc (r i) (w i)))
end Lang
namespace Lang
open BindTM LoopTM
variable {ι:Type}
private theorem accumulate(a t z:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (t i)++(field (a i)++(field (z i)++w i)))
   (fun i=>field (t i)++(field (a i)++(field (z i+a i)++w i))):=by
 let r:=fun i j=>field (t i)++(field (a i)++(field (z i+j)++w i))
 have duplicate:PC (fun i=>r i 0) (fun i=>field (a i)++r i 0):=by
  simpa only[r,Nat.add_zero,flatMap_cons,flatMap_nil,append_nil] using
   Reg.copy 1 (fun i=>[t i]) (fun _=>rfl) a (fun i=>field (z i)++w i)
 refine seqC duplicate (countDn a r ?_ ?_)
 ·refine ⟨1,1,fun i j hj=>?_⟩
  simp only[r,length_append,markLen,pow_one,one_mul]
  omega
 ·simpa only[r,flatMap_cons,flatMap_nil,append_nil,append_assoc,
   Nat.add_assoc] using
   Reg.incr 3 (fun e:Edge a=>
    [a e.val.1-e.val.2,t e.val.1,a e.val.1]) (fun _=>rfl)
    (fun e=>z e.val.1+e.val.2) (fun e=>w e.val.1)
private theorem product(a b:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (a i*b i)++w i):=by
 let r:=fun i j=>field (a i)++(field (a i*j)++w i)
 have setup:PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (b i)++r i 0):=by
  simpa only[r,Nat.mul_zero,show field 0=[false] from rfl,cons_append,nil_append,
   flatMap_cons,flatMap_nil,append_nil,
   append_assoc] using
   Reg.insAt 2 (fun i=>[b i,a i]) (fun _=>rfl) false w
 refine seqC setup (seqC (countDn b r ?_ ?_)
  (wipe a (fun i=>field (a i*b i)++w i)))
 ·refine ⟨2,2,fun i j hj=>?_⟩
  simp only[r,length_append,markLen,Nat.mul_zero]
  let N:=b i+(a i+1+(0+1+(w i).length))+1
  have bound:a i*j≤N^2:=by
   rw[pow_two]
   exact Nat.mul_le_mul (by unfold N; omega) (by unfold N; omega)
  have linear:N≤N^2:=Nat.le_self_pow (by decide) _
  unfold N at bound linear
  omega
 ·simpa only[r,Nat.mul_succ] using
   accumulate (fun e:Edge b=>a e.val.1) (fun e=>b e.val.1-e.val.2)
    (fun e=>a e.val.1*e.val.2) (fun e=>w e.val.1)
end Lang
namespace Lang
open BindTM LoopTM
private theorem enc_cons(m:ℕ)(r:Env)(w:Word):
  enc (m::r) w=field m++enc r w:=by
 simp only[enc,flatMap_cons,append_assoc]
private theorem write_field{f:Env→ℕ} (ev:Eval f):Writes (fun v=>field (f v)):=by
 intro ι v r d h w
 let k:=fun i=>f (v i)
 let x:=fun i (j:ℕ)=>enc (r i) (field j++w i)
 have zero:PC (fun i=>field (k i)++enc (r i) (w i))
   (fun i=>field (k i)++x i 0):=by
  have e:=Reg.insAt (d+1) (fun i=>k i::r i)
   (fun i=>by simp[h.size]) false w
  simpa only[x,enc,flatMap_cons,append_assoc,
   show field 0=[false] from rfl,singleton_append] using e
 have width:∃b q:ℕ,∀i,∀j<k i,
   (x i j).length≤b*(k i+(x i 0).length+1)^q:=by
  refine ⟨1,1,fun i j hj=>?_⟩
  simp only[x,enc,length_append,markLen,pow_one,one_mul]
  omega
 have step:PC
   (fun e:Edge k=>field (k e.val.1-e.val.2)++x e.val.1 e.val.2)
   (fun e=>field (k e.val.1-e.val.2)++x e.val.1 (e.val.2+1)):=by
  have inc:=Reg.incr (d+1)
   (fun e:Edge k=>(k e.val.1-e.val.2)::r e.val.1)
   (fun e=>by simp[h.size]) (fun e=>e.val.2) (fun e=>w e.val.1)
  simpa only[x,enc,flatMap_cons,append_assoc] using inc
 exact seqC (ev h w) (seqC zero (countDn k x width step))
private theorem Print.writes{g} (hg:Print g) (numbers:∀f,Num f→Eval f):Writes g:=by
 induction hg with
 | fieldOf hf=>exact write_field (numbers _ hf)
 | nil=>
  intro ι v r d h w
  exact ignoreStep _
 | @append f g _ _ left right=>
  intro ι v r d h w
  simpa only[append_assoc] using
   seqC (right h w) (left h (fun i=>g (v i)++w i))
end Lang
namespace Lang
open BindTM
private theorem evaluate(f:Env→ℕ) (hf:Num f):Eval f:=by
 induction hf with
 | const n=>intro ι v r d h w; exact pushConst n _
 | var j=>exact loadReg j
 | add _ _ a b=>exact a.bin b Nat.add sumPair
 | sub _ _ a b=>exact a.bin b Nat.sub diffPair
 | mul _ _ a b=>exact a.bin b Nat.mul product
end Lang
namespace Gap
open BindTM
private def gap(u:Word) (m:ℕ) (w:Word):List (Option Bool):=
 u.map some++List.replicate m none++w.map some
private def Run{s:ℕ} (M:Machine s) (a b:List (Option Bool)) (t:ℕ):Prop:=
 ∃(k:ℕ) (z:BindTM.Cfg s),k≤t∧(BindTM.tick M)^[k] (some (TM0.init a))=some z∧
  TM0.step M z=none∧z.Tape=Tape.mk₁ b
end Gap
namespace Gap
open BindTM LoopTM
variable {ι:Type}
private theorem append_flag(b:ι→Bool)(x:ι→Word)(f:Bool→Word):
  PC (fun i=>b i::x i) (fun i=>x i++f (b i)):=by
 refine CondTM.by_head _ _ ?_ ?_
 ·let J:={i // (b i::x i).head?=some true}
  have hb (e:J):b e.val=true:=Option.some.inj e.property
  simp only[hb]
  exact seqC (CondTM.remove_flag (fun _=>true) (fun e:J=>x e.val))
   (CG.clean_wrap _ [] (f true))
 ·let J:={i // (b i::x i).head?≠some true}
  have hb (e:J):b e.val=false:=Bool.eq_false_iff.mpr fun he=>
   e.property (congrArg some he)
  simp only[hb]
  exact seqC (CondTM.remove_flag (fun _=>false) (fun e:J=>x e.val))
   (CG.clean_wrap _ [] (f false))
private theorem walk_step(k:ℕ)(l:ι→List ℕ)(hl:∀i,(l i).length=k)
  (b:ι→Bool) (r:ι→Word) (f:Bool→Word):
  PC (fun i=>(l i).flatMap field++b i::r i)
   (fun i=>(l i).flatMap field++(r i++f (b i))):=by
 have hp:=CondTM.peek k l (fun i=>b i::r i) hl
 have ha:=append_flag b (fun i=>(l i).flatMap field++b i::r i) f
 simp only[append_assoc,cons_append] at ha
 exact seqC hp (seqC ha
  (Reg.delAt k l hl b (fun i=>r i++f (b i))))
private theorem walk(k:ℕ)(l:ι→List ℕ)(hl:∀i,(l i).length=k)
  (x w:ι→Word) (f:Bool→Word):
  PC (fun i=>field (x i).length++((l i).flatMap field++(x i++w i)))
   (fun i=>(l i).flatMap field++(w i++(x i).flatMap f)):=by
 let n (i:ι):=(x i).length
 let tape (i:ι) (j:ℕ):=
  (l i).flatMap field++((x i).drop j++(w i++((x i).take j).flatMap f))
 have width:∃b q:ℕ,∀i,∀j<n i,(tape i j).length≤b*(n i+(tape i 0).length+1)^q:=by
  let B:=(f true).length+(f false).length
  have bound (s:Word):(s.flatMap f).length≤B*s.length:=by
   induction s with
   | nil=>simp
   | cons b s ih=>
    rw[flatMap_cons,length_append,length_cons,Nat.mul_succ]
    have:(f b).length≤B:=by cases b <;> unfold B <;> omega
    omega
  refine ⟨B+1,1,fun i j hj=>?_⟩
  have hb:=(bound ((x i).take j)).trans
   (Nat.mul_le_mul_left B (show ((x i).take j).length≤n i+(tape i 0).length+1 by
    rw[List.length_take]; omega))
  rw[pow_one,Nat.add_mul,one_mul]
  simp only[tape,n,List.drop_zero,List.take_zero,flatMap_nil,append_nil,
   length_append,List.length_drop] at hb ⊢
  omega
 have step:PC (fun e:Edge n=>field (n e.val.1-e.val.2)++tape e.val.1 e.val.2)
   (fun e=>field (n e.val.1-e.val.2)++tape e.val.1 (e.val.2+1)):=by
  let bit (e:Edge n):=(x e.val.1)[e.val.2]'e.property
  have hd (e:Edge n):(x e.val.1).drop e.val.2=
    bit e::(x e.val.1).drop (e.val.2+1):=
   List.drop_eq_getElem_cons e.property
  have ht (e:Edge n):(x e.val.1).take (e.val.2+1)=
    (x e.val.1).take e.val.2++[bit e]:=
   List.take_succ_eq_append_getElem e.property
  have h:=walk_step (k+1)
   (fun e:Edge n=>(n e.val.1-e.val.2)::l e.val.1)
   (fun e=>by simp[hl]) bit
   (fun e=>(x e.val.1).drop (e.val.2+1)++
    (w e.val.1++((x e.val.1).take e.val.2).flatMap f)) f
  simpa only[tape,hd,ht,List.flatMap_append,flatMap_cons,flatMap_nil,
   append_nil,append_assoc,cons_append] using h
 simpa only[tape,n,List.drop_zero,List.take_zero,flatMap_nil,append_nil,
  List.drop_length,List.take_length,nil_append] using Lang.countDn n tape width step
end Gap
namespace Gap
open BindTM Lang
variable {ι:Type}
private theorem wipe_regs(d:ℕ)(l:ι→List ℕ)(hl:∀i,(l i).length=d)(w:ι→Word):
  PC (fun i=>enc (l i) (w i)) w:=by
 induction d generalizing l with
 | zero=>
  have he (i:ι):l i=[]:=List.length_eq_zero_iff.mp (hl i)
  simp only[he,enc,flatMap_nil,nil_append]
  exact ignoreStep w
 | succ d ih=>
  have he (i:ι):enc (l i) (w i)=
    field ((l i).headD 0)++enc (l i).tail (w i):=by
   have hs:=hl i
   cases h:l i with
   | nil=>simp[h] at hs
   | cons a r=>simp[enc]
  simp only[he]
  exact seqC (wipe (fun i=>(l i).headD 0) (fun i=>enc (l i).tail (w i)))
   (ih (fun i=>(l i).tail) (fun i=>by simp[hl]))
private theorem print_regs(fs:List (Env→ℕ))(h:∀f∈fs,Num f):
  Print (fun v=>(fs.map (fun f=>f v)).flatMap field):=by
 induction fs with
 | nil=>exact Print.nil
 | cons f fs ih=>
  exact (Print.fieldOf (h f List.mem_cons_self)).append
   (ih (fun g hg=>h g (List.mem_cons_of_mem _ hg)))
private theorem regs(d:ℕ)(l:ι→List ℕ)(hl:∀i,(l i).length=d)(w:ι→Word)
  (fs:List (Env→ℕ)) (h:∀f∈fs,Num f):
  PC (fun i=>enc (l i) (w i))
   (fun i=>enc (fs.map (fun f=>f (l i))) (w i)):=by
 have frame:Frame l l d:=⟨hl,fun j=>⟨j,fun _=>rfl⟩,fun _=>le_rfl⟩
 have hw:=wipe_regs d l hl (fun i=>enc (fs.map (fun f:Env→ℕ=>f (l i))) (w i))
 exact seqC ((print_regs fs h).writes evaluate frame w) hw
end Gap
namespace Gap.Dup
open Reg (chain)
private abbrev State:=Fin 34
private abbrev Config:=TM0.Cfg (Option Bool) State
private abbrev Strip:=List (Option Bool)
private def tag(b:Bool) (q₀ q₁:State):State:=if b then q₁ else q₀
private def M:Machine 33:=fun q a=>
 match q.val with
 | 0=>some (1,.move .left)
 | 1=>some (2,.move .left)
 | 2=>some (3,.write (some false))
 | 3=>some (4,.move .right)
 | 4=>some (5,.move .right)
 | 5=>
  match a with
  | none=>some (20,.move .right)
  | some b=>some (tag b 6 7,.write none)
 | 6=>some (8,.move .left)
 | 7=>some (9,.move .left)
 | 8=>some (10,.write (some false))
 | 9=>some (11,.write (some true))
 | 10=>if a.isSome then some (10,.move .left) else some (12,.write (some true))
 | 11=>if a.isSome then some (11,.move .left) else some (13,.write (some true))
 | 12=>if a.isSome then some (12,.move .right) else some (14,.move .right)
 | 13=>if a.isSome then some (13,.move .right) else some (15,.move .right)
 | 14=>if a.isSome then some (14,.move .right) else some (16,.move .right)
 | 15=>if a.isSome then some (15,.move .right) else some (17,.move .right)
 | 16=>if a.isSome then some (16,.move .right) else some (18,.write (some false))
 | 17=>if a.isSome then some (17,.move .right) else some (18,.write (some true))
 | 18=>if a.isSome then some (18,.move .left) else some (19,.move .left)
 | 19=>if a.isSome then some (19,.move .left) else some (5,.move .right)
 | 20=>
  match a with
  | none=>some (30,.move .left)
  | some b=>some (tag b 21 22,.write none)
 | 21=>some (23,.move .left)
 | 22=>some (24,.move .left)
 | 23=>some (25,.move .left)
 | 24=>some (26,.move .left)
 | 25=>some (27,.write (some false))
 | 26=>some (27,.write (some true))
 | 27=>some (28,.move .right)
 | 28=>some (29,.move .right)
 | 29=>some (20,.move .right)
 | 30=>some (31,.move .left)
 | 31=>some (32,.move .left)
 | 32=>if a.isSome then some (32,.move .left) else some (33,.move .right)
 | _=>none
private def B(w:Word):Strip:=w.map some
private theorem bytes_append(u v:Word):B (u++v)=B u++B v:=
 map_append
private theorem bytes_cons(b:Bool) (u:Word):B (b::u)=some b::B u:=rfl
private def right(l r:Strip):Tape (Option Bool):=Tape.mk₂ l r
private def left(l r:Strip):Tape (Option Bool):=
 ⟨(ListBlank.mk l).head,(ListBlank.mk l).tail,ListBlank.mk r⟩
private theorem turn_left(l r:Strip):(right l r).move .left=left l r:=by
 simp only[right,left,Tape.mk₂,Tape.move,Tape.mk',ListBlank.cons_head_tail]
private theorem turn_right(l r:Strip):(left l r).move .right=right l r:=by
 rw[←turn_left,Tape.move_left_right]
private def R(q:State) (l r:Strip):Config:=⟨q,right l r⟩
private def L(q:State) (l r:Strip):Config:=⟨q,left l r⟩
private abbrev run:=Reg.run M
private theorem trim(q:State)(l r:Strip)(n:ℕ):
  R q l (r++List.replicate n none)=R q l r:=by
 have h:ListBlank.mk r=ListBlank.mk (r++List.replicate n none):=
  Quotient.sound (show BlankRel r (r++List.replicate n none) from Or.inl ⟨n,rfl⟩)
 unfold R right Tape.mk₂
 rw[←h]
private theorem moveL{q q':State}(l r:Strip)
  (h:M q (right l r).head=some (q',.move .left)):
  run (R q l r) (L q' l r) 1:=by
 change (M q (right l r).head).map _=_
 rw[h]
 change some (⟨q',(right l r).move .left⟩:Config)=_
 rw[turn_left]
 rfl
private theorem moveR{q q':State}(l r:Strip)
  (h:M q (left l r).head=some (q',.move .right)):
  run (L q l r) (R q' l r) 1:=by
 change (M q (left l r).head).map _=_
 rw[h]
 change some (⟨q',(left l r).move .right⟩:Config)=_
 rw[turn_right]
 rfl
private theorem scanL(q:State)(u:Word)(l r:Strip)
  (h:∀b:Bool,M q (some b)=some (q,.move .left)):
  run (L q (B u++l) r) (L q l (B u.reverse++r)) u.length:=by
 induction u generalizing r with
 | nil=>rfl
 | cons b u ih=>
  have hs:run (L q (B (b::u)++l) r) (L q (B u++l) (some b::r)) 1:=by
   change (M q (some b)).map _=_
   rw[h]
   rfl
  simpa only[reverse_cons,bytes_append,append_assoc,length_cons,
   Nat.one_add,show B [b]=[some b] from rfl,singleton_append]
   using chain hs (ih (some b::r))
private theorem scanR(q:State)(u:Word)(l r:Strip)
  (h:∀b:Bool,M q (some b)=some (q,.move .right)):
  run (R q l (B u++r)) (R q (B u.reverse++l) r) u.length:=by
 induction u generalizing l with
 | nil=>rfl
 | cons b u ih=>
  have hs:run (R q l (B (b::u)++r)) (R q (some b::l) (B u++r)) 1:=by
   change (M q (some b)).map _=_
   rw[h]
   rfl
  simpa only[reverse_cons,bytes_append,append_assoc,length_cons,
   Nat.one_add,show B [b]=[some b] from rfl,singleton_append]
   using chain hs (ih (some b::l))
private def prefixWord(p:Word):=field p.length++p
private def stage(p r:Word):Config:=
 R 5 (none::B (prefixWord p).reverse) (B r++none::B p)
private theorem begin_run(x:Word):run (R 0 [] (B x)) (stage [] x) 5:=by
 have h0:run (R 0 [] (B x)) (L 1 [] (B x)) 1:=moveL _ _ rfl
 have h1:run (L 1 [] (B x)) (R 5 [none,some false] (B x)) 4:=rfl
 change run _ (R 5 [none,some false] (B x++List.replicate 1 none)) _
 rw[trim]
 exact chain h0 h1
private theorem grow_left(u:Word)(b:Bool)(tail:Strip):
  run (R 5 (none::B u.reverse) (some b::tail))
   (R (tag b 14 15) (none::B (true::(u++[b])).reverse) tail)
   (2*u.length+8):=by
 have h0:run (R 5 (none::B u.reverse) (some b::tail))
   (L (tag b 10 11) (B (u++[b]).reverse) (none::tail)) 3:=by
  rw[List.reverse_append,bytes_append]
  cases b <;> rfl
 have h1:=scanL (tag b 10 11) (u++[b]).reverse [] (none::tail)
  (fun _=>by cases b <;> rfl)
 rw[append_nil,reverse_reverse,length_reverse] at h1
 have h2:run (L (tag b 10 11) [] (B (u++[b])++none::tail))
   (R (tag b 12 13) [] (B (true::(u++[b]))++none::tail)) 1:=by
  cases b <;> rfl
 have h3:=scanR (tag b 12 13) (true::(u++[b])) [] (none::tail)
  (fun _=>by cases b <;> rfl)
 rw[append_nil] at h3
 have h4:run (R (tag b 12 13) (B (true::(u++[b])).reverse) (none::tail))
   (R (tag b 14 15) (none::B (true::(u++[b])).reverse) tail) 1:=by
  cases b <;> rfl
 rw[show 2*u.length+8=3+(u++[b]).reverse.length+1+(true::(u++[b])).length+1 by
  simp only[length_reverse,length_append,length_cons,length_nil]; omega,
  length_reverse]
 exact chain (chain (chain (chain h0 h1) h2) h3) h4
private theorem grow_right(p r:Word)(b:Bool)(l:Strip):
  run (R (tag b 14 15) l (B r++none::B p))
   (L 19 (B r.reverse++l) (none::B (p++[b])))
   (r.length+2*p.length+4):=by
 have h0:=scanR (tag b 14 15) r l (none::B p) (fun _=>by cases b <;> rfl)
 have h1:run (R (tag b 14 15) (B r.reverse++l) (none::B p))
   (R (tag b 16 17) (none::(B r.reverse++l)) (B p)) 1:=by
  cases b <;> rfl
 have h2:=scanR (tag b 16 17) p (none::(B r.reverse++l)) []
  (fun _=>by cases b <;> rfl)
 rw[append_nil] at h2
 have h3:run (R (tag b 16 17) (B p.reverse++none::(B r.reverse++l)) [])
   (L 18 (B (p++[b]).reverse++none::(B r.reverse++l)) []) 1:=by
  rw[List.reverse_append,bytes_append,append_assoc]
  cases b <;> rfl
 have h4:=scanL 18 (p++[b]).reverse (none::(B r.reverse++l)) [] (fun _=>rfl)
 rw[reverse_reverse,append_nil,length_reverse] at h4
 have h5:run (L 18 (none::(B r.reverse++l)) (B (p++[b])))
   (L 19 (B r.reverse++l) (none::B (p++[b]))) 1:=by
  exact moveL (q:=18) (q':=19) (B r.reverse++l) (none::B (p++[b])) rfl
 rw[show r.length+2*p.length+4=
   r.length+1+p.length+1+(p++[b]).length+1 by
    simp only[length_append,length_cons,length_nil]; omega]
 exact chain (chain (chain (chain (chain h0 h1) h2) h3) h4) h5
private theorem prefix_snoc(p:Word)(b:Bool):
  prefixWord (p++[b])=true::(prefixWord p++[b]):=by
 simp only[prefixWord,field,length_append,length_cons,length_nil,
  List.replicate_succ,cons_append,append_assoc]
private theorem prefix_len(p:Word):(prefixWord p).length=2*p.length+1:=by
 simp only[prefixWord,field,length_append,length_replicate,
  length_cons,length_nil]
 omega
private theorem cycle(p r:Word)(b:Bool):
  run (stage p (b::r)) (stage (p++[b]) r)
   (6*p.length+2*r.length+15):=by
 let l:=none::B (prefixWord (p++[b])).reverse
 have h0:=grow_left (prefixWord p) b (B r++none::B p)
 rw[←prefix_snoc] at h0
 have h1:=grow_right p r b l
 have h2:=scanL 19 r.reverse l (none::B (p++[b])) (fun _=>rfl)
 rw[reverse_reverse,length_reverse] at h2
 have h3:run (L 19 l (B r++none::B (p++[b]))) (stage (p++[b]) r) 1:=rfl
 rw[show 6*p.length+2*r.length+15=
   (2*(prefixWord p).length+8)+(r.length+2*p.length+4)+r.length+1 by
    rw[prefix_len]; omega]
 exact chain (chain (chain h0 h1) h2) h3
private theorem rounds(p r:Word):
  run (stage p r) (stage (p++r) [])
   (6*p.length*r.length+4*r.length^2+11*r.length):=by
 induction r generalizing p with
 | nil=>rw[append_nil]; rfl
 | cons b r ih=>
  have h:=chain (cycle p r b) (ih (p++[b]))
  rw[append_assoc,singleton_append,length_append,List.length_singleton] at h
  rw[length_cons,show 6*p.length*(r.length+1)+4*(r.length+1)^2+11*(r.length+1)=
   6*p.length+2*r.length+15+(6*(p.length+1)*r.length+4*r.length^2+11*r.length) by ring]
  exact h
private theorem slide(p:Word)(l:Strip):
  run (R 20 (none::none::l) (B p))
   (R 20 (none::none::(B p.reverse++l)) []) (7*p.length):=by
 induction p generalizing l with
 | nil=>rfl
 | cons b p ih=>
  have hs:run (R 20 (none::none::l) (B (b::p)))
    (R 20 (none::none::some b::l) (B p)) 7:=by
   cases b <;> rfl
  rw[reverse_cons,bytes_append,append_assoc,
    length_cons,show 7*(p.length+1)=7+7*p.length by omega]
  exact chain hs (ih (some b::l))
private theorem rewind(u:Word):
  run (R 20 (none::none::B u.reverse) []) (R 33 [] (B u)) (u.length+4):=by
 have h0:run (R 20 (none::none::B u.reverse) [])
   (L 30 (none::none::B u.reverse) []) 1:=moveL _ _ rfl
 have h1:run (L 30 (none::none::B u.reverse) [])
   (L 32 (B u.reverse) [none,none]) 2:=rfl
 have h2:=scanL 32 u.reverse [] [none,none] (fun _=>rfl)
 rw[append_nil,reverse_reverse,length_reverse] at h2
 have h3:run (L 32 [] (B u++[none,none])) (R 33 [] (B u++[none,none])) 1:=
  moveR _ _ rfl
 rw[←trim 33 [] (B u) 2,show u.length+4=1+2+u.length+1 by omega]
 exact chain (chain (chain h0 h1) h2) h3
private theorem finish(p:Word):
  run (stage p []) (R 33 [] (B (prefixWord p++p))) (10*p.length+6):=by
 have h0:run (stage p []) (R 20 (none::none::B (prefixWord p).reverse) (B p)) 1:=rfl
 have h1:=slide p (B (prefixWord p).reverse)
 rw[←bytes_append,←List.reverse_append] at h1
 rw[show 10*p.length+6=1+7*p.length+((prefixWord p++p).length+4) by
    rw[length_append,prefix_len]; omega]
 exact chain (chain h0 h1) (rewind (prefixWord p++p))
private theorem exact_run(x:Word):
  run (TM0.init (x.map some)) (R 33 [] (B (field x.length++x++x)))
   (4*x.length^2+21*x.length+11):=by
 have hr:=rounds [] x
 rw[nil_append,length_nil] at hr
 rw[show 4*x.length^2+21*x.length+11=
   5+(6*0*x.length+4*x.length^2+11*x.length)+(10*x.length+6) by ring]
 exact chain (chain (begin_run x) hr) (finish x)
private theorem dup{ι:Type}(x:ι→Word):
  BindTM.PC x (fun i=>field (x i).length++x i++x i):=by
 refine ⟨33,M,11,2,fun i=>⟨_,_,?_,exact_run (x i),rfl,rfl⟩⟩
 nlinarith [Nat.zero_le (x i).length]
end Gap.Dup
namespace Gap.Head
open BindTM
private theorem mark{ι:Type}(x:ι→Word):
  PC x (fun i=>field (x i).length++x i):=by
 have h:=Reg.copy 0 (fun _=>[]) (fun _=>rfl)
  (fun i=>(x i).length) (fun i=>x i++x i)
 have g:=walk 1 (fun i=>[(x i).length]) (fun _=>rfl) x x (fun _=>[])
 have a:=Dup.dup x
 have e (w:Word):w.flatMap (fun _=>([]:Word))=[]:=by
  induction w <;> simp_all only [flatMap_nil,flatMap_cons,nil_append]
 simp only[flatMap_cons,flatMap_nil,nil_append,append_nil,append_assoc,e] at a h g
 exact seqC a (seqC h g)
end Gap.Head
namespace PairCodec
private def pack(x:Word):Word:=x.flatMap (fun b=>[true,b])
private theorem pack_length(x:Word):(pack x).length=2*x.length:=by
 induction x with
 | nil=>rfl
 | cons b x ih=>
  change (true::b::pack x).length=_
  rw[length_cons,length_cons,length_cons,ih]
  omega
namespace Decode
private abbrev State:=Fin 12
private abbrev Config:=TM0.Cfg (Option Bool) State
private abbrev Cells:=List (Option Bool)
private def push(c:Option Bool):State:=
 match c with
 | none=>3
 | some false=>4
 | some true=>5
private def carry(b:Bool):State:=if b then 7 else 6
private def shift(c a:Option Bool):Option (State×TM0.Stmt (Option Bool)):=
 some (match a with | none=>8 | some b=>carry b,.write c)
private def M:Machine 11:=fun q a=>
 match q.val with
 | 0=>if a.isSome then some (1,.write none) else some (9,.move .left)
 | 1=>some (2,.move .left)
 | 2=>if a.isSome then some (2,.move .left) else some (3,.move .right)
 | 3=>shift none a
 | 4=>shift (some false) a
 | 5=>shift (some true) a
 | 6=>some (4,.move .right)
 | 7=>some (5,.move .right)
 | 8=>some (11,.move .right)
 | 9=>if a.isSome then some (9,.move .left) else some (10,.move .right)
 | 10=>none
 | _=>some (0,.move .right)
private abbrev tick(v:Option Config):=v.bind (TM0.step M)
private def run(x y:Config) (k:ℕ):Prop:=tick^[k] (some x)=some y
private theorem chain{x y z:Config}{i j:ℕ}(h:run x y i)(g:run y z j):
  run x z (i+j):=by
 unfold run at*
 rw[Nat.add_comm,Function.iterate_add_apply,h,g]
private def pos(q:State) (l r:Cells):Config:=⟨q,Tape.mk₂ l r⟩
private def back(q:State) (l:Word) (r:Cells):Config:=
 ⟨q,⟨(ListBlank.mk (l.map some)).head,(ListBlank.mk (l.map some)).tail,ListBlank.mk r⟩⟩
private theorem enter_left(q v:State)(l:Word)(r:Cells)
  (h:M q (ListBlank.mk r).head=some (v,.move .left)):
  run (pos q (l.map some) r) (back v l r) 1:=by
 change (M q (ListBlank.mk r).head).map _=_
 rw[h]
 change some (⟨v,(Tape.mk₂ (l.map some) r).move .left⟩:Config)=_
 simp only[Tape.mk₂,Tape.move,Tape.mk',ListBlank.cons_head_tail,back]
private theorem scan_left(v w:State)(l:Word)(r:Cells)
  (hs:∀b,M v (some b)=some (v,.move .left))
  (he:M v none=some (w,.move .right)):
  run (back v l r) (pos w [] (l.reverse.map some++r)) (l.length+1):=by
 induction l generalizing r with
 | nil=>
  change run (back v [] r) (pos w [] r) 1
  change (M v none).map _=_
  rw[he]
  change some (⟨w,(back v [] r).Tape.move .right⟩:Config)=_
  simp only[back,pos,Tape.move,Tape.mk₂,Tape.mk',map_nil,ListBlank.cons_head_tail]
 | cons b l ih=>
  have h:run (back v (b::l) r) (back v l (some b::r)) 1:=by
   change (M v (some b)).map _=_
   rw[hs]
   rfl
  simpa only[reverse_cons,map_append,map_cons,map_nil,append_assoc,
   singleton_append,length_cons,Nat.one_add] using chain h (ih (some b::r))
private theorem compress(x:Word)(c:Option Bool)(l r:Cells):
  run (pos (push c) l (x.map some++none::r))
   (pos 11 (x.reverse.map some++c::l) r) (2*x.length+2):=by
 induction x generalizing c l with
 | nil=>
  cases c with
  | none=>rfl
  | some b=>cases b <;> rfl
 | cons b x ih=>
  have step:run (pos (push c) l ((b::x).map some++none::r))
    (pos (push (some b)) (c::l) (x.map some++none::r)) 2:=by
   cases c with
   | none=>cases b <;> rfl
   | some d=>cases d <;> cases b <;> rfl
  rw[length_cons,show 2*(x.length+1)+2=2+(2*x.length+2) by omega]
  simpa only[reverse_cons,map_append,map_cons,map_nil,append_assoc,
   singleton_append] using chain step (ih (some b) (c::l))
private theorem trim_blank(l:Cells):ListBlank.mk (l++[none])=ListBlank.mk l:=by
 have h:ListBlank.mk ([none]:Cells)=ListBlank.mk []:=
  ListBlank.cons_head_tail (ListBlank.mk [])
 rw[←ListBlank.append_mk,h,ListBlank.append_mk,append_nil]
private def stage(l x:Word):=pos 0 (l.map some) ((pack x).map some)
private theorem shrink(l x:Word)(b:Bool):
  run (stage l (b::x)) (stage (b::l) x) (3*l.length+6):=by
 let r:=some b::(pack x).map some
 have erase:run (stage l (b::x)) (pos 1 (l.map some) (none::r)) 1:=rfl
 have start:=enter_left 1 2 l (none::r) rfl
 have scan:=scan_left 2 3 l (none::r) (fun _=>rfl) rfl
 have slide:=compress l.reverse none [] r
 rw[reverse_reverse,length_reverse] at slide
 have he:pos 11 (l.map some++[none]) r=pos 11 (l.map some) r:=by
  unfold pos Tape.mk₂
  rw[trim_blank]
 rw[he] at slide
 have last:run (pos 11 (l.map some) r) (stage (b::l) x) 1:=rfl
 rw[show 3*l.length+6=1+1+(l.length+1)+(2*l.length+2)+1 by omega]
 exact chain (chain (chain (chain erase start) scan) slide) last
private theorem process(l x:Word):
  ∃k,2*k=6*l.length*x.length+3*x.length^2+9*x.length∧
   run (stage l x) (stage (x.reverse++l) []) k:=by
 induction x generalizing l with
 | nil=>exact ⟨0,by simp,rfl⟩
 | cons b x ih=>
  obtain ⟨k,hk,h⟩:=ih (b::l)
  refine ⟨3*l.length+6+k,?_,?_⟩
  ·rw[length_cons] at hk ⊢
   rw[Nat.mul_add 2 _ k,hk]
   ring
  ·simpa only[reverse_cons,append_assoc,singleton_append] using
    chain (shrink l x b) h
private theorem exact_run(x:Word):
  ∃k,2*k=3*x.length^2+11*x.length+4∧
   run (TM0.init ((pack x).map some)) (pos 10 [] (x.map some)) k:=by
 obtain ⟨k,hk,h⟩:=process [] x
 simp only[append_nil,length_nil,Nat.mul_zero,Nat.zero_mul,Nat.zero_add] at hk h
 have h0:=enter_left 0 9 x.reverse [] rfl
 have h1:=scan_left 9 10 x.reverse [] (fun _=>rfl) rfl
 rw[reverse_reverse,length_reverse,append_nil] at h1
 refine ⟨k+1+(x.length+1),?_,chain (chain h h0) h1⟩
 omega
private theorem clean(x:Word):BindTM.Clean M (pack x) x (2*((pack x).length+1)^2):=by
 obtain ⟨k,hk,hr⟩:=exact_run x
 refine ⟨k,_,?_,hr,rfl,rfl⟩
 rw[pack_length,show 2*(2*x.length+1)^2=8*x.length^2+8*x.length+2 by ring]
 omega
end Decode
private theorem decode:BindTM.PC (fun x:Word=>x.flatMap (fun b=>[true,b])) id:=
 ⟨11,Decode.M,2,2,Decode.clean⟩
private theorem encode_family{ι:Type}(x:ι→Word):
  BindTM.PC x (fun i=>pack (x i)):=by
 have h:=Gap.walk 0 (fun _=>[]) (fun _=>rfl) x (fun _=>[]) (fun b=>[true,b])
 simp only[flatMap_nil,nil_append,append_nil] at h
 exact BindTM.seqC (Gap.Head.mark x) h
private theorem decode_family{ι:Type}(x:ι→Word):
  BindTM.PC (fun i=>pack (x i)) x:=
 ⟨11,Decode.M,2,2,fun i=>Decode.clean (x i)⟩
end PairCodec
namespace PairSim
private abbrev A:=Option Bool
private abbrev B:=ListBlank A
private abbrev Q(s:ℕ):=Fin 17×Fin (s+1)
private abbrev PairCfg(s:ℕ):=TM0.Cfg A (Q s)
variable {s:ℕ}
private def tag(a:A):=a.map (fun _=>true)
private def encode(x:Word):Word:=x.flatMap (fun b=>[true,b])
private def renc(r:B):B:=r.flatMap (fun a=>[tag a,a]) ⟨2,rfl⟩
private def lenc(l:List A):B:=ListBlank.mk (l.flatMap (fun a=>[a,some true]))
private theorem rcons(r:B)(a:A):
  renc (r.cons a)=((renc r).cons a).cons (tag a):=by
 rw[renc,ListBlank.cons_flatMap]
 rfl
private theorem rsplit(r:B):
  renc r=((renc r.tail).cons r.head).cons (tag r.head):=by
 rw[←rcons,ListBlank.cons_head_tail]
private theorem rword(x:Word):renc (ListBlank.mk (x.map some))=
  ListBlank.mk ((encode x).map some):=by
 induction x with
 | nil=>rfl
 | cons b x ih=>
  change renc ((ListBlank.mk (x.map some)).cons (some b))=_
  rw[rcons,ih]
  rfl
private def machine(M:Machine s):TM0.Machine A (Q s):=fun ⟨p,q⟩ a=>
 match p.val with
 | 0=>some ((1,q),.move .right)
 | 1=>
  match M q a with
  | none=>some ((8,q),.move .left)
  | some (j,.write b)=>some ((1,j),.write b)
  | some (j,.move .left)=>some ((if a.isSome then 2 else 3,j),.move .left)
  | some (j,.move .right)=>some ((4,j),.move .left)
 | 2=>some ((6,q),.write (some true))
 | 3=>some ((6,q),.write none)
 | 4=>some ((5,q),.write (some true))
 | 5=>some ((7,q),.move .right)
 | 6=>some ((1,q),.move .left)
 | 7=>some ((0,q),.move .right)
 | 8=>some ((9,q),.write (some true))
 | 9=>some ((10,q),.move .left)
 | 10=>some ((11,q),.write none)
 | 11=>some ((12,q),.move .left)
 | 12=>if a.isSome then some ((9,q),.write none) else some ((13,q),.move .right)
 | 13=>if a.isSome then some ((14,q),.move .right) else some ((13,q),.move .right)
 | 14=>some ((if a.isSome then 15 else 16,q),.move .left)
 | 16=>some ((15,q),.write none)
 | _=>none
private def cfg(q:Fin (s+1)) (a:A) (l:List A) (u:A) (r:B):PairCfg s:=
 ⟨(1,q),a,(lenc l).cons u,renc r⟩
private def run(M:Machine s) (x y:PairCfg s) (k:ℕ):Prop:=
 (fun o=>Option.bind o (TM0.step (machine M)))^[k] (some x)=some y
variable (M:Machine s)(q j:Fin (s+1))(a:A)(l:List A)(u:A)(r:B)
private theorem chain{x y z:PairCfg s}{k t:ℕ}(h:run M x y k)(g:run M y z t):
  run M x z (k+t):=by
 unfold run at*
 rw[Nat.add_comm k t,Function.iterate_add_apply,h,g]
private theorem write(b:A)(h:M q a=some (j,.write b)):
  run M (cfg q a l u r) (cfg j b l u r) 1:=by
 change (machine M (1,q) a).map _=_
 simp only[machine,h]
 rfl
private theorem right(h:M q a=some (j,.move .right)):
  run M (cfg q a l u r) (cfg j r.head (a::l) (tag r.head) r.tail) 5:=by
 unfold run cfg
 rw[rsplit r]
 revert r
 intro r
 refine r.induction_on ?_
 intro r
 simp only[Function.iterate_succ_apply,Function.iterate_zero_apply,Option.bind_some,
  TM0.step,machine,h,Tape.move,Tape.write]
 rfl
private theorem left(h:M q a=some (j,.move .left)):
  ∃b v,ListBlank.mk l=(ListBlank.mk l.tail).cons b∧
  run M (cfg q a l u r) (cfg j b l.tail v (r.cons a)) 3:=by
 cases l with
 | nil=>
  refine ⟨none,none,?_,?_⟩
  ·exact (ListBlank.cons_head_tail (ListBlank.mk ([]:List A))).symm
  have e:(lenc []).cons none=lenc []:=ListBlank.cons_head_tail (ListBlank.mk ([]:List A))
  unfold run cfg
  rw[rcons,List.tail_nil,e]
  cases a <;> simp only[Function.iterate_succ_apply,Function.iterate_zero_apply,
   Option.bind_some,TM0.step,machine,h,Tape.move,Tape.write] <;> rfl
 | cons b l=>
  refine ⟨b,some true,rfl,?_⟩
  unfold run cfg
  rw[rcons]
  cases a <;> simp only[Function.iterate_succ_apply,Function.iterate_zero_apply,
   Option.bind_some,TM0.step,machine,h,Tape.move,Tape.write] <;> rfl
private theorem simulate(x:Word)(k:ℕ)(z:BindTM.Cfg s)
  (e:(BindTM.tick M)^[k] (some (TM0.init (x.map some)))=some z):
  ∃(d:ℕ) (w:List A) (v:A),d≤5*k+1∧w.length≤k∧
  ListBlank.mk w=z.Tape.left∧
  run M (TM0.init ((encode x).map some)) (cfg z.q z.Tape.head w v z.Tape.right) d:=by
 induction k generalizing z with
 | zero=>
  simp only[Function.iterate_zero_apply,Option.some.injEq] at e
  subst z
  refine ⟨1,[],tag (ListBlank.mk (x.map some)).head,by decide,by decide,rfl,?_⟩
  unfold TM0.init Tape.mk₁ Tape.mk₂
  rw[←rword,rsplit]
  cases x <;> rfl
 | succ k ih=>
  rw[Function.iterate_succ_apply'] at e
  cases ht:(BindTM.tick M)^[k] (some (TM0.init (x.map some))) with
  | none=>rw[ht] at e; change (none:Option (BindTM.Cfg s))=some z at e; cases e
  | some y=>
   obtain ⟨d,w,v,hd,hw,hl,hr⟩:=ih y ht
   rw[ht] at e
   change TM0.step M y=some z at e
   simp only[TM0.step,Option.map_eq_some_iff] at e
   rcases e with ⟨⟨j,u⟩,h,rfl⟩
   cases u with
   | write b=>exact ⟨d+1,w,v,by omega,by omega,hl,chain M hr (write M _ _ _ _ _ _ b h)⟩
   | move dir=>
    cases dir with
    | right=>
     refine ⟨d+5,y.Tape.head::w,tag y.Tape.right.head,by omega,by simp; omega,?_,
      chain M hr (right M _ _ _ _ _ _ h)⟩
     change (ListBlank.mk w).cons _=y.Tape.left.cons _
     rw[hl]
    | left=>
     obtain ⟨b,t,he,hs⟩:=left M y.q j y.Tape.head w v y.Tape.right h
     have hb:y.Tape.left.head=b:=by rw[←hl,he,ListBlank.head_cons]
     refine ⟨d+3,w.tail,t,by omega,by simp; omega,?_,?_⟩
     ·change ListBlank.mk w.tail=y.Tape.left.tail
      rw[←hl,he,ListBlank.tail_cons]
     ·change run M _ (cfg j y.Tape.left.head w.tail t (y.Tape.right.cons y.Tape.head)) _
      rw[hb]
      exact chain M hr hs
private def pad:ℕ→B→B
 | 0,b=>b
 | n+1,b=>(pad n b).cons none
private theorem pad_step(n:ℕ) (b:B):pad n (b.cons none)=pad (n+1) b:=by
 induction n with
 | zero=>rfl
 | succ n ih=>exact congrArg (ListBlank.cons none) ih
private def atHead(p:Fin 17) (q:Fin (s+1)) (l:B) (r:B):PairCfg s:=⟨(p,q),Tape.mk' l r⟩
private def emp:B:=ListBlank.mk []
private theorem clear(b:B):
  run M (atHead 9 q (lenc l) b) (atHead 13 q emp (pad (2*l.length+1) b)) (4*l.length+4):=by
 induction l generalizing b with
 | nil=>
  have h:emp.cons none=emp:=ListBlank.cons_head_tail emp
  obtain ⟨v,d,rfl⟩:=ListBlank.exists_cons b
  refine d.induction_on ?_
  intro w
  change run M _ (atHead 13 q emp ((ListBlank.mk (v::w)).cons none)) 4
  rw[show atHead 13 q emp ((ListBlank.mk (v::w)).cons none)=
    atHead 13 q (emp.cons none) ((ListBlank.mk (v::w)).cons none) by rw[h]]
  unfold run
  rfl
 | cons a l ih=>
  have h:run M (atHead 9 q (lenc (a::l)) b)
    (atHead 9 q (lenc l) ((b.cons none).cons none)) 4:=by
   obtain ⟨v,d,rfl⟩:=ListBlank.exists_cons b
   refine d.induction_on ?_
   intro w
   unfold run
   rfl
  have H:=chain M h (ih ((b.cons none).cons none))
  rw[pad_step,pad_step] at H
  rw[length_cons,show 2*(l.length+1)+1=2*l.length+1+1+1 by omega,
   show 4*(l.length+1)+4=4+(4*l.length+4) by omega]
  exact H
private theorem sweep(b:B)(n:ℕ):
  run M (atHead 13 q emp (pad n b)) (atHead 13 q emp b) n:=by
 induction n with
 | zero=>unfold run; rfl
 | succ n ih=>
  have one:run M (atHead 13 q emp (pad (n+1) b)) (atHead 13 q emp (pad n b)) 1:=by
   rw[pad]
   generalize pad n b=c
   have e:emp.cons none=emp:=ListBlank.cons_head_tail emp
   refine c.induction_on ?_
   intro w
   rw[show atHead 13 q emp (ListBlank.mk w)=
    atHead 13 q (emp.cons none) (ListBlank.mk w) by rw[e]]
   unfold run
   rfl
  rw[show n+1=1+n by omega] at*
  exact chain M one ih
private theorem finish(h:M q a=none):
  ∃k,k≤6*l.length+11∧
   run M (cfg q a l u r) (atHead 15 q emp (renc (r.cons a))) k:=by
 let b:=((renc r).cons a).cons (some true)
 have ini:run M (cfg q a l u r) (atHead 9 q (lenc l) b) 2:=by
  unfold run cfg b
  generalize renc r=c
  refine c.induction_on ?_
  intro w
  simp only[Function.iterate_succ_apply,Function.iterate_zero_apply,Option.bind_some,
   TM0.step,machine,h,Tape.move,Tape.write]
  rfl
 have t:=chain M (chain M ini (clear M q l b)) (sweep M q b (2*l.length+1))
 have last:∃k,k≤3∧run M (atHead 13 q emp b) (atHead 15 q emp (renc (r.cons a))) k:=by
  unfold b run
  rw[rcons]
  generalize renc r=w
  refine w.induction_on ?_
  intro w
  cases a with
  | none=>exact ⟨3,by decide,rfl⟩
  | some a=>exact ⟨2,by decide,rfl⟩
 obtain ⟨d,hd,hf⟩:=last
 exact ⟨_,by omega,chain M t hf⟩
private def labels(s:ℕ):Q s ≃ Fin (17*s+16+1):=
 finProdFinEquiv.trans (finCongr (by omega))
private theorem labels_zero:labels s default=0:=by
 apply Fin.ext
 change (0+(s+1)*0:ℕ)=0
 simp
private def linear:Machine (17*s+16):=fun i b=>
 (machine M ((labels s).symm i) b).map fun ju=>(labels s ju.1,ju.2)
private def relabel(x:PairCfg s):BindTM.Cfg (17*s+16):=⟨labels s x.q,x.Tape⟩
private theorem one_tick(z:PairCfg s):
  BindTM.tick (linear M) (some (relabel z))=(TM0.step (machine M) z).map relabel:=by
 rcases z with ⟨p,T⟩
 simp only[BindTM.tick,Option.bind_some,relabel,TM0.step,linear,Equiv.symm_apply_apply]
 cases h:machine M p T.head with
 | none=>rfl
 | some ju=>rcases ju with ⟨j,u⟩; cases u <;> rfl
private theorem run_linear(x y:PairCfg s)(k:ℕ)(h:run M x y k):
  (BindTM.tick (linear M))^[k] (some (relabel x))=some (relabel y):=by
 let f:=fun o=>Option.bind o (TM0.step (machine M))
 have H:∀i,(BindTM.tick (linear M))^[i] (some (relabel x))=
   (f^[i] (some x)).map relabel:=by
  intro i
  induction i with
  | zero=>rfl
  | succ i ih=>
   rw[Function.iterate_succ_apply',Function.iterate_succ_apply' f,ih]
   cases e:f^[i] (some x) with
   | none=>rfl
   | some z=>exact one_tick M z
 rw[H]
 change f^[k] (some x)=some y at h
 rw[h]
 rfl
private theorem cleans(x y:Word)(t:ℕ)(h:OutputsWithin M x y t):
  BindTM.Clean (linear M) (encode x) (encode y) (11*t+12):=by
 obtain ⟨z,⟨⟨⟨k,he⟩,hk⟩⟩,hh,hy⟩:=h
 change k≤t at hk
 obtain ⟨d,w,v,hd,hw,_,hr⟩:=simulate M x k z he
 have halt:M z.q z.Tape.head=none:=by
  simpa only[TM0.step,Option.map_eq_none_iff] using hh
 obtain ⟨j,hj,hf⟩:=finish M _ _ w v z.Tape.right halt
 change z.Tape.right.cons z.Tape.head=ListBlank.mk (y.map some) at hy
 rw[hy,rword] at hf
 have rr:=run_linear M _ _ _ (chain M hr hf)
 have init:relabel (TM0.init ((encode x).map some):PairCfg s)=
   TM0.init ((encode x).map some):=by
  unfold relabel TM0.init
  rw[labels_zero]
  rfl
 rw[init] at rr
 refine ⟨d+j,_,by omega,rr,?_,rfl⟩
 change BindTM.tick (linear M) (some (relabel _))=none
 rw[one_tick]
 rfl
private theorem encoded_clean{ι:Type}{x y:ι→Word}(h:PolyTransduces x y):
  BindTM.PC (fun i=>encode (x i)) (fun i=>encode (y i)):=by
 obtain ⟨s,N,a,p,ht⟩:=h
 refine ⟨_,linear N,11*a+12,p,fun i=>?_⟩
 obtain ⟨k,z,hk,he,hh,hy⟩:=cleans N _ _ _ (ht i)
 refine ⟨k,z,?_,he,hh,hy⟩
 have hp:(x i).length+1≤(encode (x i)).length+1:=by
  change (x i).length+1≤(PairCodec.pack (x i)).length+1
  rw[PairCodec.pack_length]
  omega
 have ha:=Nat.pow_le_pow_left hp p
 have hb:1≤((encode (x i)).length+1)^p:=Nat.one_le_pow _ _ (Nat.succ_pos _)
 rw[Nat.add_mul,Nat.mul_assoc]
 exact le_trans hk (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))
  (by simpa only[Nat.mul_one] using (Nat.mul_le_mul_left 12 hb)))
private theorem clean{ι:Type}{x y:ι→Word}(h:PolyTransduces x y):
  BindTM.PC x y:=
 BindTM.seqC (BindTM.seqC (PairCodec.encode_family x) (encoded_clean h))
  (PairCodec.decode_family y)
end PairSim
namespace Gap
open BindTM
private abbrev Store:=Tape (Option Bool)
private def Framed(a b:Store) (n:ℕ) (w:Word):Prop:=
 (∀i:ℤ,i<n→b.nth i=a.nth i)∧
 (∀j:ℕ,b.nth ((n+j:ℕ):ℤ)=(w.map some).getI j)
private theorem Framed.head{a b n w}(h:Framed a b n w)(hn:1≤n):
  b.head=a.head:=h.1 0 (by omega)
private theorem Framed.unique{a b c n w}(h:Framed a b n w)(g:Framed a c n w):
  b=c:=by
 have he (i:ℤ):b.nth i=c.nth i:=by
  by_cases hi:i<n
  ·rw[h.1 i hi,g.1 i hi]
  ·have e:i=((n+(i.toNat-n):ℕ):ℤ):=by omega
   rw[e,h.2,g.2]
 rw[←Tape.mk'_left_right₀ b,←Tape.mk'_left_right₀ c]
 congr 1
 ·exact ListBlank.ext fun j=>he (Int.negSucc j)
 ·apply ListBlank.ext
  intro j
  rw[Tape.right₀_nth,Tape.right₀_nth,he]
private theorem gap_framed(u:Word)(m:ℕ)(w:Word):
  Framed (Tape.mk₁ (u.map some)) (Tape.mk₁ (gap u m w)) (u.length+m) w:=by
 let l:=u.map some++List.replicate m none
 have hl:l.length=u.length+m:=by simp[l]
 have nth (x:List (Option Bool)) (i:ℕ):(Tape.mk₁ x).nth i=x.getI i:=by
  rw[Tape.mk₁,Tape.mk₂,Tape.mk'_nth_nat,ListBlank.nth_mk]
 constructor
 ·intro i hi
  cases i with
  | negSucc n=>rfl
  | ofNat n=>
   change (n:ℤ)<((u.length+m:ℕ):ℤ) at hi
   change (Tape.mk₁ (l++w.map some)).nth (n:ℤ)=(Tape.mk₁ (u.map some)).nth (n:ℤ)
   rw[nth,nth,List.getI_append _ _ _ (by omega)]
   by_cases h:n<(u.map some).length
   ·exact List.getI_append _ _ _ h
   ·have h':(u.map some).length≤n:=by omega
    have he:n-(u.map some).length<(List.replicate m (none:Option Bool)).length:=by
     simp only[List.length_map,length_replicate] at*
     omega
    unfold l
    rw[List.getI_append_right _ _ _ h',List.getI_eq_default _ h',
     List.getI_eq_getElem _ he,List.getElem_replicate]
    rfl
 ·intro j
  change (Tape.mk₁ (l++w.map some)).nth ((u.length+m+j:ℕ):ℤ)=_
  rw[nth,List.getI_append_right _ _ _ (by omega),hl,Nat.add_sub_cancel_left]
private theorem Framed.left{a b n w}(h:Framed a b n w):
  Framed (a.move .left) (b.move .left) (n+1) w:=by
 constructor
 ·intro i hi
  rw[Tape.move_left_nth,Tape.move_left_nth,h.1 _ (by omega)]
 ·intro j
  rw[Tape.move_left_nth,show ((n+1+j:ℕ):ℤ)-1=((n+j:ℕ):ℤ) by omega,h.2]
private theorem Framed.right{a b n w}(h:Framed a b n w)(hn:1≤n):
  Framed (a.move .right) (b.move .right) (n-1) w:=by
 constructor
 ·intro i hi
  rw[Tape.move_right_nth,Tape.move_right_nth,h.1 _ (by omega)]
 ·intro j
  rw[Tape.move_right_nth,show ((n-1+j:ℕ):ℤ)+1=((n+j:ℕ):ℤ) by omega,h.2]
private theorem Framed.write{a b n w}(h:Framed a b n w)(hn:1≤n)(x:Option Bool):
  Framed (a.write x) (b.write x) n w:=by
 constructor
 ·intro i hi
  rw[Tape.write_nth,Tape.write_nth,h.1 _ hi]
 ·intro j
  rw[Tape.write_nth,ite_eq_right (by omega),h.2]
variable {s:ℕ}
private theorem frame_step(M:Machine s)(z z':Cfg s)(b:Store)(n:ℕ)(w:Word)
  (h:Framed z.Tape b n w) (hn:1≤n) (he:TM0.step M z=some z'):
  ∃n' b',n≤n'+1∧n'≤n+1∧Framed z'.Tape b' n' w∧
   TM0.step M ⟨z.q,b⟩=some ⟨z'.q,b'⟩:=by
 simp only[TM0.step,Option.map_eq_some_iff] at he
 rcases he with ⟨⟨q,act⟩,hq,rfl⟩
 cases act with
 | write x=>
  refine ⟨n,b.write x,by omega,by omega,h.write hn x,?_⟩
  simp only[TM0.step,h.head hn,hq]
  rfl
 | move d=>
  cases d with
  | left=>
   refine ⟨n+1,b.move .left,by omega,le_rfl,h.left,?_⟩
   simp only[TM0.step,h.head hn,hq]
   rfl
  | right=>
   refine ⟨n-1,b.move .right,by omega,by omega,h.right hn,?_⟩
   simp only[TM0.step,h.head hn,hq]
   rfl
private theorem frame_steps(M:Machine s)(u w:Word)(m k:ℕ)(z:Cfg s)
  (he:(tick M)^[k] (some (TM0.init (u.map some)))=some z) (hm:k≤u.length+m):
  ∃n b,u.length+m≤n+k∧n≤u.length+m+k∧Framed z.Tape b n w∧
   (tick M)^[k] (some (TM0.init (gap u m w)))=some ⟨z.q,b⟩:=by
 induction k generalizing z with
 | zero=>
  simp only[Function.iterate_zero_apply,Option.some.injEq] at he
  subst z
  exact ⟨u.length+m,_,by omega,by omega,gap_framed u m w,rfl⟩
 | succ k ih=>
  rw[Function.iterate_succ_apply'] at he ⊢
  cases hz:(tick M)^[k] (some (TM0.init (u.map some))) with
  | none=>
   rw[hz] at he
   change (none:Option (Cfg s))=some z at he
   cases he
  | some y=>
   rw[hz] at he
   obtain ⟨n,b,lo,hi,hb,hr⟩:=ih y hz (by omega)
   obtain ⟨n',b',lo',hi',hb',hs⟩:=frame_step M y z b n w hb (by omega) he
   refine ⟨n',b',by omega,by omega,hb',?_⟩
   rw[hr]
   exact hs
private theorem splice{s:ℕ}(M:Machine s)(u v w:Word)(t m:ℕ)
  (h:BindTM.Clean M u v t) (hm:2*t+1≤m):
  ∃d,1≤d∧d≤u.length+m+t∧Run M (gap u m w) (gap v d w) t:=by
 have hv:=CB.output_bound M u v t (forget h)
 obtain ⟨k,z,hk,he,hh,ht⟩:=h
 obtain ⟨n,b,lo,hi,hb,hr⟩:=frame_steps M u w m k z he (by omega)
 let d:=n-v.length
 have hd:1≤d:=by unfold d; omega
 refine ⟨d,hd,by unfold d; omega,k,⟨z.q,b⟩,hk,hr,?_,?_⟩
 ·have eq:b.head=z.Tape.head:=hb.head (by omega)
  have stop:M z.q z.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hh
  simp only[TM0.step,eq,stop,Option.map_none]
 ·have hf:=gap_framed v d w
  rw[show v.length+d=n by unfold d; omega,←ht] at hf
  exact hb.unique hf
end Gap
namespace Gap.Close
open BindTM
open Reg (run chain)
private abbrev Cells:=List (Option Bool)
private def R(q:Fin 17) (l:Word) (r:Cells):Cfg 16:=
 ⟨q,Tape.mk₂ (l.map some) r⟩
private def pull(last:Bool):Fin 17:=if last then 3 else 2
private def finish(last:Bool):Fin 17:=if last then 16 else 0
private def machine:Machine 16:=fun q a=>
 match q.val with
 | 0=>some (if a.isSome then 0 else 1,.move .right)
 | 1=>some (pull a.isSome,.move .left)
 | 2=>some (4,.move .left)
 | 3=>some (5,.move .left)
 | 4=>some (match a with | none=>12 | some b=>if b then 7 else 6,.move .right)
 | 5=>some (match a with | none=>13 | some b=>if b then 9 else 8,.move .right)
 | 6=>some (10,.write (some false))
 | 7=>some (10,.write (some true))
 | 8=>some (11,.write (some false))
 | 9=>some (11,.write (some true))
 | 10=>some (2,.move .left)
 | 11=>some (3,.move .left)
 | 12=>some (14,.write none)
 | 13=>some (15,.write none)
 | 14=>some (0,.move .right)
 | 15=>some (16,.move .right)
 | _=>none
private theorem scan(v l:Word)(r:Cells):
  run machine (R 0 l (v.map some++r)) (R 0 (v.reverse++l) r) v.length:=by
 induction v generalizing l with
 | nil=>rfl
 | cons a v ih=>
  have h:run machine (R 0 l (some a::(v.map some++r)))
    (R 0 (a::l) (v.map some++r)) 1:=rfl
  simpa only[map_cons,cons_append,length_cons,reverse_cons,
   append_assoc,nil_append,Nat.one_add,Nat.succ_eq_add_one] using chain h (ih (a::l))
private theorem shift(last:Bool)(l:Word)(b:Option Bool)(r:Cells):
  run machine (R (pull last) l (b::r))
   (R (finish last) [] (l.reverse.map some++r)) (4*l.length+4):=by
 induction l generalizing b r with
 | nil=>
  have he:ListBlank.mk [none]=ListBlank.mk ([]:Cells):=
   ListBlank.cons_head_tail (ListBlank.mk [])
  have h:run machine (R (pull last) [] (b::r))
    (R (if last then 13 else 12) [] (b::r)) 2:=by
   cases last
   ·change some (⟨12,((Tape.mk₂ [] (b::r)).move .left).move .right⟩:Cfg 16)=_
    rw[Tape.move_left_right]
    rfl
   ·change some (⟨13,((Tape.mk₂ [] (b::r)).move .left).move .right⟩:Cfg 16)=_
    rw[Tape.move_left_right]
    rfl
  have h':run machine (R (if last then 13 else 12) [] (b::r))
    (R (finish last) [] r) 2:=by
   cases last
   ·change some (⟨0,Tape.mk' (ListBlank.mk [none]) (ListBlank.mk r)⟩:Cfg 16)=_
    rw[he]
    rfl
   ·change some (⟨16,Tape.mk' (ListBlank.mk [none]) (ListBlank.mk r)⟩:Cfg 16)=_
    rw[he]
    rfl
  exact chain (i:=2) (j:=2) h h'
 | cons a l ih=>
  have h:run machine (R (pull last) (a::l) (b::r))
    (R (pull last) l (some a::some a::r)) 4:=by
   cases last <;> cases a <;> rfl
  rw[reverse_cons,map_append,append_assoc,length_cons,
   show 4*(l.length+1)+4=4+(4*l.length+4) by omega]
  exact chain h (ih (some a) (some a::r))
private theorem once(v:Word)(b:Option Bool)(r:Cells):
  run machine (R 0 [] (v.map some++none::b::r))
   (R (finish b.isSome) [] (v.map some++b::r)) (5*v.length+6):=by
 have h:=scan v [] (none::b::r)
 rw[append_nil] at h
 have look:run machine (R 0 v.reverse (none::b::r))
   (R (pull b.isSome) v.reverse (none::b::r)) 2:=by
  cases b <;> rfl
 have g:=shift b.isSome v.reverse none (b::r)
 rw[reverse_reverse,length_reverse] at g
 rw[show 5*v.length+6=v.length+2+(4*v.length+4) by omega]
 exact chain (chain h look) g
private theorem exact_run(v:Word)(a:Bool)(w:Word)(d:ℕ):
  run machine (R 0 [] (gap v (d+1) (a::w)))
   (R 16 [] ((v++a::w).map some)) ((d+1)*(5*v.length+6)):=by
 induction d with
 | zero=>
  rw[map_append,Nat.zero_add,one_mul,gap,append_assoc]
  exact once v (some a) (w.map some)
 | succ d ih=>
  have h:=once v none (List.replicate d none++(a::w).map some)
  simp only[gap,append_assoc,List.replicate_succ,cons_append] at ih ⊢
  rw[Nat.succ_mul,Nat.add_comm]
  exact chain h ih
private theorem tight(v w:Word)(d:ℕ)(hw:w≠[])(hd:1≤d):
  Run machine (gap v d w) ((v++w).map some) (d*(5*v.length+6)):=by
 cases w with
 | nil=>contradiction
 | cons a w=>
  cases d with
  | zero=>omega
  | succ d=>exact ⟨_,_,le_rfl,exact_run v a w d,rfl,rfl⟩
end Gap.Close
namespace Gap.Skip
open BindTM
private def pairs(x:Word):=x.flatMap (fun b=>[true,b])
private def pack(x:Word):=x.flatMap (fun b=>[true,b])++[false]
private theorem pairs_length(x:Word):(pairs x).length=2*x.length:=by
 induction x with
 | nil=>rfl
 | cons b x ih=>
  rw[show pairs (b::x)=true::b::pairs x from rfl]
  simp only[length_cons,ih]
  omega
private theorem length(x:Word):(pack x).length=2*x.length+1:=by
 change (pairs x++[false]).length=_
 rw[length_append,pairs_length]
 rfl
private abbrev Raw:=List (Option Bool)
private abbrev ones(n:ℕ):Raw:=List.replicate n (some true)
private abbrev blanks(n:ℕ):Raw:=List.replicate n none
variable {s:ℕ}
private def R(q:Fin (s+1)) (l r:Raw):Cfg s:=⟨q,Tape.mk₂ l r⟩
private def L(q:Fin (s+1)) (l r:Raw):Cfg s:=
 ⟨q,(Tape.mk₂ l r).move .left⟩
private def Steps(M:Machine s) (x y:Cfg s) (k:ℕ):Prop:=
 (tick M)^[k] (some x)=some y
private theorem chain{M:Machine s}{x y z:Cfg s}{a b:ℕ}
  (f:Steps M x y a) (g:Steps M y z b):Steps M x z (a+b):=by
 unfold Steps at*
 rw[Nat.add_comm,Function.iterate_add_apply,f,g]
private theorem left_cons(q:Fin (s+1))(a:Option Bool)(l r:Raw):
  L q (a::l) r=R q l (a::r):=by
 have h:(Tape.mk₂ l (a::r)).move .right=Tape.mk₂ (a::l) r:=rfl
 unfold L R
 rw[←h,Tape.move_right_left]
private theorem go_left(M:Machine s)(q j:Fin (s+1))(a:Option Bool)
  (l r:Raw) (h:M q a=some (j,.move .left)):
  Steps M (L q (a::l) r) (L j l (a::r)) 1:=by
 rw[left_cons]
 change (M q a).map _=_
 rw[h]
 rfl
private theorem rewind(M:Machine s)(q e:Fin (s+1))
  (hm:∀b:Bool,M q (some b)=some (q,.move .left))
  (ht:M q none=some (e,.move .right)) (l:Word) (r:Raw):
  Steps M (L q (l.map some) r) (R e [] (l.reverse.map some++r)) (l.length+1):=by
 induction l generalizing r with
 | nil=>
  change (M q none).map _=_
  rw[ht]
  change some (⟨e,((Tape.mk₂ [] r).move .left).move .right⟩:Cfg s)=_
  rw[Tape.move_left_right]
  rfl
 | cons b l ih=>
  simpa only[reverse_cons,map_append,map_cons,map_nil,
   append_assoc,singleton_append,length_cons,Nat.one_add] using
   chain (go_left M q q (some b) (l.map some) r (hm b)) (ih (some b::r))
private def machine:Machine 6:=fun q a=>
 match q.val with
 | 0=>if a=some true then some (6,.move .right) else some (1,.move .right)
 | 1=>if a=some true then some (2,.write none) else some (3,.write none)
 | 2=>some (1,.move .right)
 | 3=>if a.isSome then some (4,.move .left) else some (3,.move .left)
 | 4=>if a.isSome then some (4,.move .left) else some (5,.move .right)
 | 6=>some (0,.move .right)
 | _=>none
private theorem scanPairs(x:Word)(l r:Raw):
  Steps machine (R 0 l ((pairs x).map some++r))
   (R 0 ((pairs x).reverse.map some++l) r) (2*x.length):=by
 induction x generalizing l with
 | nil=>rfl
 | cons b x ih=>
  have step:Steps machine (R 0 l ((pairs (b::x)).map some++r))
    (R 0 (some b::some true::l) ((pairs x).map some++r)) 2:=rfl
  rw[length_cons,show 2*(x.length+1)=2+2*x.length by omega]
  simpa only[show pairs (b::x)=true::b::pairs x from rfl,
   reverse_cons,map_append,map_cons,map_nil,
   append_assoc,cons_append,nil_append] using
   chain step (ih (some b::some true::l))
private theorem erase(m:ℕ)(l r:Raw):
  Steps machine (R 1 l (ones m++some false::r))
   (R 3 (blanks m++l) (none::r)) (2*m+1):=by
 induction m generalizing l with
 | zero=>rfl
 | succ m ih=>
  have step:Steps machine (R 1 l (ones (m+1)++some false::r))
    (R 1 (none::l) (ones m++some false::r)) 2:=by
   rw[show ones (m+1)=some true::ones m from List.replicate_succ]
   rfl
  rw[show blanks (m+1)=blanks m++[none] from List.replicate_succ',
   append_assoc,singleton_append,show 2*(m+1)+1=2+(2*m+1) by omega]
  exact chain step (ih (none::l))
private theorem cross(m:ℕ)(l r:Raw):
  Steps machine (L 3 (blanks m++l) r) (L 3 l (blanks m++r)) m:=by
 induction m generalizing r with
 | zero=>rfl
 | succ m ih=>
  have step:Steps machine (L 3 (blanks (m+1)++l) r)
    (L 3 (blanks m++l) (none::r)) 1:=by
   rw[show blanks (m+1)=none::blanks m from List.replicate_succ]
   exact go_left machine 3 3 none _ _ rfl
  have e:blanks (m+1)++r=blanks m++none::r:=by
   rw[show blanks (m+1)=blanks m++[none] from List.replicate_succ',
    append_assoc,singleton_append]
  rw[e,Nat.add_comm m 1]
  simpa only[Nat.add_comm] using chain step (ih (none::r))
private theorem prep(x:Word)(m:ℕ)(w:Word):
  Run machine ((pack x++field m++w).map some) (gap (pack x) (m+1) w)
   (20*(x.length+m+1)):=by
 let r:=w.map some
 let u:=some false::(pairs x).reverse.map some
 let v:=ones m++some false::r
 have a:=scanPairs x [] (some false::v)
 rw[append_nil] at a
 have b:Steps machine (R 0 ((pairs x).reverse.map some) (some false::v))
   (R 1 u v) 1:=rfl
 have c:=erase m u r
 have d:Steps machine (R 3 (blanks m++u) (none::r))
   (L 3 (blanks m++u) (none::r)) 1:=rfl
 have e:=cross m u (none::r)
 have f:=go_left machine 3 4 (some false) ((pairs x).reverse.map some)
  (blanks m++none::r) rfl
 have g:=rewind machine 4 5 (fun _=>rfl) rfl (pairs x).reverse
  (some false::(blanks m++none::r))
 rw[length_reverse,pairs_length,reverse_reverse] at g
 have h:=chain (chain (chain (chain (chain (chain a b) c) d) e) f) g
 have input:((pack x++field m++w).map some)=
   (pairs x).map some++some false::v:=by
  simp[pack,pairs,field,ones,v,r,List.map_replicate,append_assoc]
 have output:gap (pack x) (m+1) w=
   (pairs x).map some++some false::(blanks m++none::r):=by
  simp only[gap,pack,pairs,map_append,map_cons,map_nil,
   append_assoc,cons_append,nil_append,blanks,r,List.replicate_succ']
 rw[input,output]
 refine ⟨_,_,?_,h,rfl,rfl⟩
 omega
private theorem scan(M:Machine s)(q:Fin (s+1))(xs l r:Raw)
  (h:∀a∈xs,M q a=some (q,.move .right)):
  Steps M (R q l (xs++r)) (R q (xs.reverse++l) r) xs.length:=by
 induction xs generalizing l with
 | nil=>rfl
 | cons a xs ih=>
  have step:Steps M (R q l (a::(xs++r))) (R q (a::l) (xs++r)) 1:=by
   change (M q a).map _=_
   rw[h a List.mem_cons_self]
   rfl
  simpa only[cons_append,reverse_cons,append_assoc,
   nil_append,length_cons,Nat.one_add] using
   chain step (ih (a::l) (fun b hb=>h b (List.mem_cons_of_mem _ hb)))
private def stripMachine:Machine 4:=fun q a=>
 match q.val with
 | 0=>if a.isSome then some (0,.move .right) else some (1,.move .left)
 | 1=>some (2,.write none)
 | 2=>some (3,.move .left)
 | 3=>if a.isSome then some (3,.move .left) else some (4,.move .right)
 | _=>none
private theorem strip(x:Word):
  BindTM.Clean stripMachine (x++[false]) x (20*(x.length+1)):=by
 have a:=scan stripMachine 0 (x.map some) [] [some false] (by
  intro b hb
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hb
  rfl)
 simp only[append_nil,List.length_map,←List.map_reverse] at a
 let l:=x.reverse.map some
 have b:Steps stripMachine (R 0 l [some false]) (R 0 (some false::l) []) 1:=rfl
 have c:Steps stripMachine (R 0 (some false::l) []) (L 1 (some false::l) []) 1:=rfl
 have d:Steps stripMachine (L 1 (some false::l) []) (L 3 l []) 2:=by
  rw[left_cons]
  rfl
 have e:=rewind stripMachine 3 4 (fun _=>rfl) rfl x.reverse []
 simp only[reverse_reverse,length_reverse,append_nil] at e
 have h:=chain (chain (chain (chain a b) c) d) e
 unfold BindTM.Clean
 rw[map_append]
 refine ⟨_,_,?_,h,rfl,rfl⟩
 omega
private theorem strip_clean{ι:Type}(x:ι→Word):
  BindTM.PC (fun i=>x i++[false]) x:=by
 refine ⟨4,stripMachine,20,1,fun i=>?_⟩
 obtain ⟨k,z,hk,run,halt,tape⟩:=strip (x i)
 refine ⟨k,z,?_,run,halt,tape⟩
 simp only[pow_one,length_append,length_cons,length_nil]
 omega
end Gap.Skip
namespace Gap
open BindTM
private theorem combine{s r:ℕ}{M:Machine s}{N:Machine r}{x y z:List (Option Bool)}
  {i j t:ℕ} (h:Run M x y i) (g:Run N y z j) (ht:j+(i+1)≤t):
  Run (join M N) x z t:=by
 obtain ⟨k,u,hk,he,hh,hy⟩:=h
 obtain ⟨l,v,hl,hr,hn,hz⟩:=g
 have h1:=sim M (join M N) (inl r) (left_sim M N) _ _ _ he
 have h2:tick (join M N) (some (liftC (inl r) u))=
   some (liftC (inr s) (TM0.init y:Cfg r)):=by
  have hu:M u.q u.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hh
  have hw:join M N (inl r u.q) u.Tape.head=
    some (inr s (0:Fin (r+1)),.write u.Tape.head):=by
   simp[join,inl,u.q.isLt,hu]
  change (join M N (inl r u.q) u.Tape.head).map _=_
  rw[hw]
  change some (⟨inr s (0:Fin (r+1)),u.Tape.write u.Tape.head⟩:Cfg (s+r+1))=_
  rw[Tape.write_self,hy]
  rfl
 have h3:=sim N (join M N) (inr s) (by
  intro q c a d hstep
  rw[right_step,hstep]
  rfl) (TM0.init y) v l hr
 have htime:l+(k+1)≤t:=by omega
 refine ⟨l+(k+1),liftC (inr s) v,htime,?_,?_,hz⟩
 ·change (tick (join M N))^[l+(k+1)] (some (liftC (inl r) (TM0.init x:Cfg s)))=_
  rw[Function.iterate_add_apply,Function.iterate_succ_apply' _ k,h1,h2,h3]
 ·have hnv:N v.q v.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hn
  change (join M N (inr s v.q) v.Tape.head).map _=none
  rw[right_step,hnv]
  rfl
private theorem surround{s:ℕ}{M:Machine s}(x v w:Word)(t:ℕ)
  (h:Clean M (Skip.pack x) v t) (hw:w≠[]):
  Clean (join (join Skip.machine M) Close.machine)
   (Skip.pack x++field (2*t)++w) (v++w)
   (50*((Skip.pack x++field (2*t)++w).length+1)^2):=by
 obtain ⟨d,hd,bd,step⟩:=splice M _ _ w t (2*t+1) h le_rfl
 have prep:=combine (Skip.prep x (2*t) w) step le_rfl
 apply combine prep (Close.tight v w d hw hd)
 let D:=(Skip.pack x++field (2*t)++w).length+1
 have len:D=2*x.length+1+(2*t+1)+w.length+1:=by
  simp only[D,length_append,Skip.length,Lang.markLen]
 have hv:=CB.output_bound M _ _ _ (forget h)
 rw[Skip.length] at hv bd
 have prod:=Nat.mul_le_mul (show d≤2*D by omega) (show 5*v.length+6≤8*D by omega)
 rw[show 2*D*(8*D)=16*D^2 by ring] at prod
 have hD:D≤D^2:=by rw[pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
 change _≤50*D^2
 omega
variable {ι:Type}
private theorem framed{x y:ι→Word}(h:PC x y)(w:ι→Word)(hw:∀i,w i≠[]):
  ∃a p:ℕ,PC (fun i=>Skip.pack (x i)++
   field (2*(a*((Skip.pack (x i)).length+1)^p))++w i) (fun i=>y i++w i):=by
 have read:PC (fun i=>Skip.pack (x i)) x:=
  seqC (Skip.strip_clean (fun i=>PairCodec.pack (x i))) (PairCodec.decode_family x)
 obtain ⟨s,M,a,p,H⟩:=seqC read h
 exact ⟨a,p,_,_,50,2,fun i=>surround _ _ _ _ (H i) (hw i)⟩
end Gap
namespace Gap
open BindTM LoopTM Lang
variable {ι:Type}
private theorem rotate(m:ι→ℕ)(w:ι→Word):
  PC (fun j=>field (m j)++w j) (fun j=>w j++field (m j)):=by
 let x:=fun j t=>w j++List.replicate t true
 have h:PC (fun j=>field (m j)++w j) (fun j=>x j (m j)):=by
  have init:∀j,x j 0=w j:=by intro j; simp[x]
  suffices h:PC (fun j=>field (m j)++x j 0) (fun j=>x j (m j)) by
   simpa only[init] using h
  apply countDn m x
  ·refine ⟨1,1,fun j t ht=>?_⟩
   simp only[x,length_append,length_replicate,one_mul,pow_one]
   omega
  ·simpa only[x,nil_append,List.replicate_succ',append_assoc] using
    CG.clean_wrap
     (fun e:Edge m=>field (m e.val.1-e.val.2)++x e.val.1 e.val.2) [] [true]
 simpa only[x,field,nil_append,append_assoc] using
  seqC h (CG.clean_wrap (fun j=>x j (m j)) [] [false])
private theorem layout(x w:ι→Word)(a p:ℕ):
  PC (fun i=>field (x i).length++(x i++w i))
   (fun i=>Skip.pack (x i)++field (2*(a*((Skip.pack (x i)).length+1)^p))++w i):=by
 let u (i:ι):=field (x i).length++(x i++w i)
 let m (i:ι):=2*(a*((Skip.pack (x i)).length+1)^p)
 let l (i:ι):=[m i,(w i).length]
 let clock (v:Env):=2*(a*(2*read 1 v+1+1)^p)
 let extra (v:Env):=read 0 v-read 1 v-(read 1 v+1)
 have hc:Num clock:=
  (Num.const 2).mul ((Num.const a).mul
   (((((Num.const 2).mul (.var 1)).add (.const 1)).add (.const 1)).pow p))
 have he:Num extra:=
  ((Num.var 0).sub (.var 1)).sub ((Num.var 1).add (.const 1))
 have setup:PC u (fun i=>field (x i).length++((l i).flatMap field++(x i++w i))):=by
  refine seqC (Head.mark u) ?_
  have h:=regs 2 (fun i=>[(u i).length,(x i).length]) (fun _=>rfl)
   (fun i=>x i++w i) [read 1,clock,extra] (by
    intro g hg
    simp only[List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    ·exact .var 1
    ·exact hc
    ·exact he)
  have ec (i:ι):clock [(u i).length,(x i).length]=m i:=by
   rw[show m i=2*(a*((Skip.pack (x i)).length+1)^p) by rfl,Skip.length]
   rfl
  have ew (i:ι):extra [(u i).length,(x i).length]=(w i).length:=by
   change (u i).length-(x i).length-((x i).length+1)=_
   simp only[u,length_append,markLen]
   omega
  have er (i:ι):read 1 [(u i).length,(x i).length]=(x i).length:=rfl
  simp only[map_cons,map_nil,ec,ew,er] at h
  simpa only[l,enc,flatMap_cons,flatMap_nil,append_nil,append_assoc,u] using h
 have move:=walk 2 l (fun _=>rfl) x w (fun b=>[true,b])
 have finish:=CG.clean_wrap
  (fun i=>(l i).flatMap field++(w i++(x i).flatMap (fun b=>[true,b]))) [] [false]
 have mid:PC u
   (fun i=>field (m i)++(field (w i).length++(w i++Skip.pack (x i)))):=by
  simpa only[l,Skip.pack,nil_append,flatMap_cons,flatMap_nil,
   append_nil,append_assoc] using seqC setup (seqC move finish)
 have turn:=rotate m (fun i=>field (w i).length++(w i++Skip.pack (x i)))
 have last:=walk 0 (fun _=>[]) (fun _=>rfl) w
  (fun i=>Skip.pack (x i)++field (m i)) (fun b=>[b])
 simp only[append_assoc] at turn
 simpa only[u,m,flatMap_nil,nil_append,append_assoc,List.flatMap_singleton']
  using seqC (seqC mid turn) last
end Gap
namespace Gap
open BindTM Lang
variable {ι:Type}
private theorem right{x y:ι→Word}(h:PC x y)(w:ι→Word):
  PC (fun i=>field (x i).length++(x i++w i)) (fun i=>y i++w i):=by
 obtain ⟨a,p,run⟩:=framed h (fun i=>w i++[false]) (by simp)
 have first:=CG.clean_wrap (fun i=>field (x i).length++(x i++w i)) [] [false]
 have put:=layout x (fun i=>w i++[false]) a p
 have last:=Skip.strip_clean (fun i=>y i++w i)
 simp only[nil_append,append_assoc] at first last
 exact seqC first (seqC put (seqC run last))
private theorem swap(u v:ι→Word):
  PC (fun i=>field (u i).length++(u i++v i))
   (fun i=>field (v i).length++(v i++u i)):=by
 let n:=fun i=>(u i).length
 let z:=fun i=>field (n i)++(u i++v i)
 let r:=fun i=>[(z i).length,n i]
 have g:=regs 2 r (fun _=>rfl) (fun i=>u i++v i)
  [read 1,fun a=>read 0 a-(2*read 1 a+1)] (by
   simp only[List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
   exact ⟨.var 1,.sub (.var 0) (.add (.mul (.const 2) (.var 1)) (.const 1))⟩)
 have h (i:ι):(z i).length-(2*n i+1)=(v i).length:=by
  simp only[z,n,length_append,markLen]
  omega
 change PC (fun i=>enc [(z i).length,n i] (u i++v i))
  (fun i=>enc [n i,(z i).length-(2*n i+1)] (u i++v i)) at g
 have go:=walk 1 (fun i=>[(v i).length]) (fun _=>rfl) u v (fun b=>[b])
 simp only[h,enc,flatMap_cons,flatMap_nil,append_nil,append_assoc] at g go
 have one (w:Word):w.flatMap (fun b=>[b])=w:=by
  induction w <;> simp_all only [flatMap_nil,flatMap_cons,singleton_append]
 simp only[one] at go
 exact seqC (Head.mark z) (seqC g go)
private theorem mapped(x:ι→Word)(f:Bool→Bool):
  PC x (fun i=>(x i).map f):=by
 have hh (w:Word):w.flatMap (fun b=>[f b])=w.map f:=by
  induction w <;> simp_all only [flatMap_nil,flatMap_cons,singleton_append,
   map_cons,map_nil]
 have hw:=walk 0 (fun _=>[]) (fun _=>rfl) x (fun _=>[]) (fun b=>[f b])
 simp only[hh,flatMap_nil,nil_append,append_nil] at hw
 exact seqC (Head.mark x) hw
private theorem pair(x y z:ι→Word)(f:Bool→Bool)
  (hy:PolyTransduces x y) (hz:PolyTransduces (fun i=>(x i).map f) z):
  PolyTransduces x (fun i=>field (y i).length++y i++z i):=by
 have zclean:=seqC (mapped x f) (PairSim.clean hz)
 have one:=right (seqC zclean (Head.mark z)) x
 have two:=right (seqC (PairSim.clean hy) (Head.mark y)) z
 have copy:=Dup.dup x
 simp only[append_assoc] at one copy
 obtain ⟨s,M,c,k,run⟩:=seqC copy (seqC one (seqC (swap z x) two))
 exact ⟨s,M,c,k,fun i=>forget (run i)⟩
end Gap


private theorem pair_thm :
    ∀ (x1 : Type) (x2 x3 x4 : x1 → PEqualBQP.UniformLanguages.Word) (x5 : Bool → Bool), PEqualBQP.UniformLanguages.PolyTransduces x2 x3 → PEqualBQP.UniformLanguages.PolyTransduces (fun (x7 : x1) => List.map x5 (x2 x7)) x4 → PEqualBQP.UniformLanguages.PolyTransduces x2 fun (x8 : x1) => PEqualBQP.UniformLanguages.field (List.length (x3 x8)) ++ x3 x8 ++ x4 x8 := by
  intro ι x y z f h g
  exact Gap.pair x y z f h g
end PairMod

namespace UniformUtil

open PEqualBQP
open PEqualBQP.UniformLanguages
open PairMod

private theorem pc_to_poly {ι : Type} {x y : ι → Word} (h : BindTM.PC x y) :
    PolyTransduces x y := by
  obtain ⟨s, M, a, p, hM⟩ := h
  exact ⟨s, M, a, p, fun i => BindTM.forget (hM i)⟩

private theorem concatPC {ι : Type} {x y z : ι → Word}
    (hy : BindTM.PC x y) (hz : BindTM.PC x z) :
    BindTM.PC x (fun i => y i ++ z i) := by
  have h1 : PolyTransduces x y := pc_to_poly hy
  have h2 : PolyTransduces (fun i => (x i).map id) z := by
    have hid : (fun i => (x i).map id) = x := by
      funext i
      induction x i with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [hid]
    exact pc_to_poly hz
  have hpair := PairSim.clean (Gap.pair x y z id h1 h2)
  have hpair' : BindTM.PC x (fun i => field (y i).length ++ (y i ++ z i)) := by
    simpa only [List.append_assoc] using hpair
  exact BindTM.seqC hpair' (Lang.wipe (fun i => (y i).length) (fun i => y i ++ z i))

private theorem dropTail4 {ι : Type} (r0 r1 r2 r3 : ι → ℕ) (w : ι → Word) :
    BindTM.PC
      (fun i => Lang.enc [r0 i, r1 i, r2 i, r3 i] (w i))
      (fun i => Lang.enc [r0 i, r1 i, r2 i, r3 i] []) := by
  let u (i : ι) : Word := Lang.enc [r0 i, r1 i, r2 i, r3 i] (w i)
  let sum4 : Lang.Env → ℕ := fun v =>
    (((Lang.read 1 v + 1) + (Lang.read 2 v + 1)) + (Lang.read 3 v + 1)) + (Lang.read 4 v + 1)
  let rem4 : Lang.Env → ℕ := fun v => Lang.read 0 v - sum4 v
  have hsum4 : Lang.Num sum4 :=
    ((((Lang.Num.var 1).add (.const 1)).add ((Lang.Num.var 2).add (.const 1))).add
      ((Lang.Num.var 3).add (.const 1))).add ((Lang.Num.var 4).add (.const 1))
  have hrem4 : Lang.Num rem4 := (Lang.Num.var 0).sub hsum4
  have h1 : BindTM.PC u (fun i => Lang.enc [(u i).length, r0 i, r1 i, r2 i, r3 i] (w i)) := by
    simpa only [u, Lang.enc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc] using Gap.Head.mark u
  have h2 := Gap.regs 5
    (fun i => [(u i).length, r0 i, r1 i, r2 i, r3 i]) (fun _ => rfl) w
    [rem4, Lang.read 1, Lang.read 2, Lang.read 3, Lang.read 4]
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨hrem4, Lang.Num.var 1, Lang.Num.var 2, Lang.Num.var 3, Lang.Num.var 4⟩)
  have hrem_eq (i : ι) : rem4 [(u i).length, r0 i, r1 i, r2 i, r3 i] = (w i).length := by
    change (Lang.enc [r0 i, r1 i, r2 i, r3 i] (w i)).length -
      ((((r0 i + 1) + (r1 i + 1)) + (r2 i + 1)) + (r3 i + 1)) = (w i).length
    simp only [Lang.enc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, Lang.markLen]
    omega
  have h2' : BindTM.PC
      (fun i => Lang.enc [(u i).length, r0 i, r1 i, r2 i, r3 i] (w i))
      (fun i => field (w i).length ++ ([r0 i, r1 i, r2 i, r3 i].flatMap field ++ (w i ++ []))) := by
    have e1 (i : ι) : Lang.read 1 [(u i).length, r0 i, r1 i, r2 i, r3 i] = r0 i := rfl
    have e2 (i : ι) : Lang.read 2 [(u i).length, r0 i, r1 i, r2 i, r3 i] = r1 i := rfl
    have e3 (i : ι) : Lang.read 3 [(u i).length, r0 i, r1 i, r2 i, r3 i] = r2 i := rfl
    have e4 (i : ι) : Lang.read 4 [(u i).length, r0 i, r1 i, r2 i, r3 i] = r3 i := rfl
    simpa only [List.map_cons, List.map_nil, hrem_eq, e1, e2, e3, e4,
      Lang.enc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc] using h2
  have h3 := Gap.walk 4 (fun i => [r0 i, r1 i, r2 i, r3 i]) (fun _ => rfl)
    w (fun _ => []) (fun _ => [])
  have hnil (x : Word) : x.flatMap (fun _ => ([] : Word)) = [] := by
    induction x with
    | nil => rfl
    | cons a l ih => simp [ih]
  have h3' : BindTM.PC
      (fun i => field (w i).length ++ ([r0 i, r1 i, r2 i, r3 i].flatMap field ++ (w i ++ [])))
      (fun i => Lang.enc [r0 i, r1 i, r2 i, r3 i] []) := by
    simpa only [hnil, List.append_nil, Lang.enc] using h3
  exact BindTM.seqC h1 (BindTM.seqC h2' h3')

private def cnotCode (j off : ℕ) : Word := field 3 ++ field j ++ field (off + j)

private theorem mem_range_lt {k m : ℕ} (h : k ∈ List.range m) : k < m := by
  induction m with
  | zero => simp at h
  | succ m ih =>
    rw [List.range_succ, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · have := ih h; omega
    · omega

private theorem flatMap_cnotCode_len (l : List ℕ) (off B : ℕ)
    (hB : ∀ k ∈ l, (cnotCode k off).length ≤ B) :
    (l.flatMap (fun k => cnotCode k off)).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := hB k List.mem_cons_self
    have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    omega

private theorem fanoutPC {ι : Type} (n off : ι → ℕ) :
    BindTM.PC
      (fun i => field (n i) ++ field (off i))
      (fun i => (List.range (n i)).flatMap (fun j => cnotCode j (off i))) := by
  let tail (i : ι) (t : ℕ) : Word :=
    field (off i) ++ ((List.range (n i)).drop (n i - t)).flatMap (fun j => cnotCode j (off i))
  have htail0 (i : ι) : tail i 0 = field (off i) := by
    have hd : (List.range (n i)).drop (n i) = [] :=
      List.drop_eq_nil_of_le (by simp)
    simp [tail, hd]
  have htailN (i : ι) :
      tail i (n i) = field (off i) ++ (List.range (n i)).flatMap (fun j => cnotCode j (off i)) := by
    simp [tail]
  have hwidth : ∃ b q : ℕ, ∀ i, ∀ j < n i,
      (tail i j).length ≤ b * (n i + (tail i 0).length + 1) ^ q := by
    refine ⟨7, 2, fun i j hj => ?_⟩
    rw [htail0]
    have hmem : ∀ k ∈ (List.range (n i)).drop (n i - j),
        (cnotCode k (off i)).length ≤ 2 * n i + off i + 6 := by
      intro k hk
      have hkr : k ∈ List.range (n i) := by
        rw [← List.take_append_drop (n i - j) (List.range (n i))]
        exact List.mem_append.mpr (Or.inr hk)
      have hklt : k < n i := mem_range_lt hkr
      simp only [cnotCode, List.length_append, Lang.markLen]
      omega
    have hfl := flatMap_cnotCode_len ((List.range (n i)).drop (n i - j)) (off i)
      (2 * n i + off i + 6) hmem
    have hdl : ((List.range (n i)).drop (n i - j)).length ≤ n i := by
      rw [List.length_drop, List.length_range]; omega
    have hfl2 : (((List.range (n i)).drop (n i - j)).flatMap (fun k => cnotCode k (off i))).length ≤
        n i * (2 * n i + off i + 6) :=
      le_trans hfl (Nat.mul_le_mul_right _ hdl)
    have htl : (tail i j).length =
        (off i + 1) +
          (((List.range (n i)).drop (n i - j)).flatMap (fun k => cnotCode k (off i))).length := by
      simp only [tail, List.length_append, Lang.markLen]
    have hN : n i + (field (off i)).length + 1 = n i + off i + 2 := by
      rw [Lang.markLen]; omega
    rw [htl, hN, pow_two]
    nlinarith
  have hstep : BindTM.PC
      (fun e : LoopTM.Edge n => field (n e.val.1 - e.val.2) ++ tail e.val.1 e.val.2)
      (fun e : LoopTM.Edge n => field (n e.val.1 - e.val.2) ++ tail e.val.1 (e.val.2 + 1)) := by
    let jExpr : Lang.Env → ℕ := fun v => Lang.read 0 v - 1
    have hj : Lang.Num jExpr := (Lang.Num.var 0).sub (.const 1)
    let pCnot : Lang.Env → Word := fun v =>
      field 3 ++ (field (jExpr v) ++ field (Lang.read 1 v + jExpr v))
    have hp : Lang.Print pCnot :=
      (Lang.Print.fieldOf (.const 3)).append
        ((Lang.Print.fieldOf hj).append (Lang.Print.fieldOf ((Lang.Num.var 1).add hj)))
    let rv (e : LoopTM.Edge n) : Lang.Env := [n e.val.1 - e.val.2, off e.val.1]
    have hframe : Lang.Frame rv rv 2 :=
      ⟨fun _ => rfl, fun k => ⟨k, fun _ => rfl⟩, fun _ => le_rfl⟩
    let rest (e : LoopTM.Edge n) : Word :=
      ((List.range (n e.val.1)).drop (n e.val.1 - e.val.2)).flatMap
        (fun k => cnotCode k (off e.val.1))
    have hw := hp.writes Lang.evaluate hframe rest
    have hLHS (e : LoopTM.Edge n) :
        Lang.enc (rv e) (rest e) = field (n e.val.1 - e.val.2) ++ tail e.val.1 e.val.2 := by
      simp only [Lang.enc, rv, tail, rest, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
    have hRHS (e : LoopTM.Edge n) :
        Lang.enc (rv e) (pCnot (rv e) ++ rest e) =
          field (n e.val.1 - e.val.2) ++ tail e.val.1 (e.val.2 + 1) := by
      have hlt : n e.val.1 - (e.val.2 + 1) < (List.range (n e.val.1)).length := by
        rw [List.length_range]; have := e.property; omega
      have hdrop : (List.range (n e.val.1)).drop (n e.val.1 - (e.val.2 + 1)) =
          (n e.val.1 - e.val.2 - 1) :: (List.range (n e.val.1)).drop (n e.val.1 - e.val.2) := by
        rw [List.drop_eq_getElem_cons hlt, List.getElem_range]
        have h2 : n e.val.1 - (e.val.2 + 1) + 1 = n e.val.1 - e.val.2 := by
          have := e.property; omega
        have h1 : n e.val.1 - (e.val.2 + 1) = n e.val.1 - e.val.2 - 1 := by
          have := e.property; omega
        rw [h2, h1]
      have hpc : pCnot (rv e) = cnotCode (n e.val.1 - e.val.2 - 1) (off e.val.1) := rfl
      simp only [Lang.enc, rv, tail, rest, hdrop, hpc, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
    simpa only [hLHS, hRHS] using hw
  have hloop := Lang.countDn n tail hwidth hstep
  have hloop' : BindTM.PC
      (fun i => field (n i) ++ field (off i))
      (fun i => field (off i) ++ (List.range (n i)).flatMap (fun j => cnotCode j (off i))) := by
    simpa only [htail0, htailN] using hloop
  exact BindTM.seqC hloop'
    (Lang.wipe off (fun i => (List.range (n i)).flatMap (fun j => cnotCode j (off i))))

private def shiftCode (off : ℕ) : ∀ {w : ℕ}, QGate w → Word
  | _, .rnand g => field 0 ++ field (off + g.a.val) ++ field (off + g.b.val) ++ field (off + g.dst.val)
  | _, .H q => field 1 ++ field (off + q.val)
  | _, .T q => field 2 ++ field (off + q.val)
  | _, .CNOT c t => field 3 ++ field (off + c.val) ++ field (off + t.val)

private def gateTag {w : ℕ} : QGate w → ℕ
  | .rnand _ => 0
  | .H _ => 1
  | .T _ => 2
  | .CNOT _ _ => 3

private def gateBody {w : ℕ} : QGate w → Word
  | .rnand g => field g.a.val ++ field g.b.val ++ field g.dst.val
  | .H q => field q.val
  | .T q => field q.val
  | .CNOT c t => field c.val ++ field t.val

private theorem gate_code_split {w : ℕ} (g : QGate w) :
    g.code = field (gateTag g) ++ gateBody g := by
  cases g <;> simp [QGate.code, Nand.code, gateTag, gateBody, List.append_assoc]

private theorem shiftFieldAt {ι : Type} (rem off a : ι → ℕ) (rest : ι → Word) :
    BindTM.PC
      (fun i => field (rem i) ++ field (off i) ++ field (a i) ++ rest i)
      (fun i => field (rem i) ++ field (off i) ++ rest i ++ field (off i + a i)) := by
  have h1 := Gap.regs 3
    (fun i => [rem i, off i, a i]) (fun _ => rfl) rest
    [fun v => Lang.read 1 v + Lang.read 2 v, Lang.read 0, Lang.read 1]
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨(Lang.Num.var 1).add (Lang.Num.var 2), Lang.Num.var 0, Lang.Num.var 1⟩)
  have h1' : BindTM.PC
      (fun i => field (rem i) ++ field (off i) ++ field (a i) ++ rest i)
      (fun i => field (off i + a i) ++ (field (rem i) ++ field (off i) ++ rest i)) := by
    have e0 (i : ι) : Lang.read 0 [rem i, off i, a i] = rem i := rfl
    have e1 (i : ι) : Lang.read 1 [rem i, off i, a i] = off i := rfl
    have e2 (i : ι) : Lang.read 2 [rem i, off i, a i] = a i := rfl
    simpa only [List.map_cons, List.map_nil, e0, e1, e2, Lang.enc,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using h1
  have h2 := Gap.rotate (fun i => off i + a i)
    (fun i => field (rem i) ++ field (off i) ++ rest i)
  simpa only [List.append_assoc] using BindTM.seqC h1' h2

private theorem shiftOneGate {ι : Type} (w : ι → ℕ) (rem off : ι → ℕ)
    (g : ∀ i, QGate (w i)) (rest : ι → Word) :
    BindTM.PC
      (fun i => field (rem i) ++ field (off i) ++ (g i).code ++ rest i)
      (fun i => field (rem i) ++ field (off i) ++ rest i ++ shiftCode (off i) (g i)) := by
  let S (i : ι) : Word := field (rem i) ++ field (off i) ++ gateBody (g i) ++ rest i
  let Y (i : ι) : Word := field (rem i) ++ field (off i) ++ rest i ++ shiftCode (off i) (g i)
  have hmove := Gap.regs 3
    (fun i => [rem i, off i, gateTag (g i)]) (fun _ => rfl)
    (fun i => gateBody (g i) ++ rest i)
    [Lang.read 2, Lang.read 0, Lang.read 1]
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨Lang.Num.var 2, Lang.Num.var 0, Lang.Num.var 1⟩)
  have hmove' : BindTM.PC
      (fun i => field (rem i) ++ field (off i) ++ (g i).code ++ rest i)
      (fun i => field (gateTag (g i)) ++ S i) := by
    have e0 (i : ι) : Lang.read 0 [rem i, off i, gateTag (g i)] = rem i := rfl
    have e1 (i : ι) : Lang.read 1 [rem i, off i, gateTag (g i)] = off i := rfl
    have e2 (i : ι) : Lang.read 2 [rem i, off i, gateTag (g i)] = gateTag (g i) := rfl
    have hL (i : ι) :
        Lang.enc [rem i, off i, gateTag (g i)] (gateBody (g i) ++ rest i) =
          field (rem i) ++ field (off i) ++ (g i).code ++ rest i := by
      rw [gate_code_split]
      simp only [Lang.enc, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    have hR (i : ι) :
        Lang.enc ([Lang.read 2, Lang.read 0, Lang.read 1].map
            (fun f => f [rem i, off i, gateTag (g i)]))
          (gateBody (g i) ++ rest i) =
          field (gateTag (g i)) ++ S i := by
      simp only [List.map_cons, List.map_nil, e0, e1, e2, Lang.enc, S,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    simpa only [hL, hR] using hmove
  refine BindTM.seqC hmove' ?_
  refine CondTM.by_head (fun i => field (gateTag (g i)) ++ S i) Y ?_ ?_
  · let J1 := {i : ι // (field (gateTag (g i)) ++ S i).head? = some true}
    have hstep1 (e : J1) :
        field (gateTag (g e.val)) ++ S e.val =
          true :: (field (gateTag (g e.val) - 1) ++ S e.val) := by
      cases hg : g e.val with
      | rnand ng =>
        exfalso; have hp := e.property
        rw [hg] at hp
        change some false = some true at hp
        exact Bool.false_ne_true (Option.some.inj hp)
      | H q => rfl
      | T q => rfl
      | CNOT c t => rfl
    have hrem1 : BindTM.PC
        (fun e : J1 => field (gateTag (g e.val)) ++ S e.val)
        (fun e : J1 => field (gateTag (g e.val) - 1) ++ S e.val) := by
      simpa only [hstep1] using
        CondTM.remove_flag (fun _ : J1 => true)
          (fun e : J1 => field (gateTag (g e.val) - 1) ++ S e.val)
    refine BindTM.seqC hrem1 ?_
    refine CondTM.by_head
      (fun e : J1 => field (gateTag (g e.val) - 1) ++ S e.val)
      (fun e : J1 => Y e.val) ?_ ?_
    · let J11 := {e : J1 // (field (gateTag (g e.val) - 1) ++ S e.val).head? = some true}
      have hstep2 (e : J11) :
          field (gateTag (g e.val.val) - 1) ++ S e.val.val =
            true :: (field (gateTag (g e.val.val) - 2) ++ S e.val.val) := by
        cases hg : g e.val.val with
        | rnand ng =>
          exfalso; have hp := e.val.property
          rw [hg] at hp
          change some false = some true at hp
          exact Bool.false_ne_true (Option.some.inj hp)
        | H q =>
          exfalso; have hp := e.property
          rw [hg] at hp
          change some false = some true at hp
          exact Bool.false_ne_true (Option.some.inj hp)
        | T q => rfl
        | CNOT c t => rfl
      have hrem2 : BindTM.PC
          (fun e : J11 => field (gateTag (g e.val.val) - 1) ++ S e.val.val)
          (fun e : J11 => field (gateTag (g e.val.val) - 2) ++ S e.val.val) := by
        simpa only [hstep2] using
          CondTM.remove_flag (fun _ : J11 => true)
            (fun e : J11 => field (gateTag (g e.val.val) - 2) ++ S e.val.val)
      refine BindTM.seqC hrem2 ?_
      refine CondTM.by_head
        (fun e : J11 => field (gateTag (g e.val.val) - 2) ++ S e.val.val)
        (fun e : J11 => Y e.val.val) ?_ ?_
      · let J21 := {e : J11 // (field (gateTag (g e.val.val) - 2) ++ S e.val.val).head? = some true}
        let idx (e : J21) : ι := e.val.val.val
        let c3 (e : J21) : ℕ := match g (idx e) with | .CNOT c _ => c.val | _ => 0
        let t3 (e : J21) : ℕ := match g (idx e) with | .CNOT _ t => t.val | _ => 0
        have hcn (e : J21) :
            field (gateTag (g (idx e)) - 2) ++ S (idx e) = true :: (false :: S (idx e)) ∧
            gateBody (g (idx e)) = field (c3 e) ++ field (t3 e) ∧
            shiftCode (off (idx e)) (g (idx e)) =
              field 3 ++ field (off (idx e) + c3 e) ++ field (off (idx e) + t3 e) := by
          cases hg : g (idx e) with
          | rnand ng =>
            exfalso; have hp := e.val.val.property
            dsimp only [idx] at hg; rw [hg] at hp
            change some false = some true at hp
            exact Bool.false_ne_true (Option.some.inj hp)
          | H q =>
            exfalso; have hp := e.val.property
            dsimp only [idx] at hg; rw [hg] at hp
            change some false = some true at hp
            exact Bool.false_ne_true (Option.some.inj hp)
          | T q =>
            exfalso; have hp := e.property
            dsimp only [idx] at hg; rw [hg] at hp
            change some false = some true at hp
            exact Bool.false_ne_true (Option.some.inj hp)
          | CNOT c t =>
            dsimp only [c3, t3]; rw [hg]; exact ⟨rfl, rfl, rfl⟩
        have hcn1 (e : J21) := (hcn e).1
        have hcn2 (e : J21) := (hcn e).2.1
        have hcn3 (e : J21) := (hcn e).2.2
        have p1 : BindTM.PC
            (fun e : J21 => field (gateTag (g (idx e)) - 2) ++ S (idx e))
            (fun e : J21 => false :: S (idx e)) := by
          simpa only [hcn1] using
            CondTM.remove_flag (fun _ : J21 => true) (fun e : J21 => false :: S (idx e))
        have p2 : BindTM.PC (fun e : J21 => false :: S (idx e)) (fun e : J21 => S (idx e)) :=
          CondTM.remove_flag (fun _ : J21 => false) (fun e : J21 => S (idx e))
        have p3 : BindTM.PC
            (fun e : J21 => S (idx e))
            (fun e : J21 => field (rem (idx e)) ++ field (off (idx e)) ++ field (c3 e) ++
              (field (t3 e) ++ rest (idx e) ++ field 3)) := by
          have h := CG.clean_wrap (fun e : J21 => S (idx e)) [] (field 3)
          simpa only [S, hcn2, List.nil_append, List.append_assoc] using h
        have p4 := shiftFieldAt (fun e : J21 => rem (idx e)) (fun e : J21 => off (idx e)) c3
          (fun e : J21 => field (t3 e) ++ rest (idx e) ++ field 3)
        have p5 := shiftFieldAt (fun e : J21 => rem (idx e)) (fun e : J21 => off (idx e)) t3
          (fun e : J21 => rest (idx e) ++ field 3 ++ field (off (idx e) + c3 e))
        have p45 : BindTM.PC
            (fun e : J21 => field (rem (idx e)) ++ field (off (idx e)) ++ field (c3 e) ++
              (field (t3 e) ++ rest (idx e) ++ field 3))
            (fun e : J21 => Y (idx e)) := by
          have p4' : BindTM.PC
              (fun e : J21 => field (rem (idx e)) ++ field (off (idx e)) ++ field (c3 e) ++
                (field (t3 e) ++ rest (idx e) ++ field 3))
              (fun e : J21 => field (rem (idx e)) ++ field (off (idx e)) ++ field (t3 e) ++
                (rest (idx e) ++ field 3 ++ field (off (idx e) + c3 e))) := by
            simpa only [List.append_assoc] using p4
          have p5' : BindTM.PC
              (fun e : J21 => field (rem (idx e)) ++ field (off (idx e)) ++ field (t3 e) ++
                (rest (idx e) ++ field 3 ++ field (off (idx e) + c3 e)))
              (fun e : J21 => Y (idx e)) := by
            simpa only [Y, hcn3, List.append_assoc] using p5
          exact BindTM.seqC p4' p5'
        exact BindTM.seqC p1 (BindTM.seqC p2 (BindTM.seqC p3 p45))
      · let J20 := {e : J11 // (field (gateTag (g e.val.val) - 2) ++ S e.val.val).head? ≠ some true}
        let idx (e : J20) : ι := e.val.val.val
        let q2 (e : J20) : ℕ := match g (idx e) with | .T q => q.val | _ => 0
        have ht (e : J20) :
            field (gateTag (g (idx e)) - 2) ++ S (idx e) = false :: S (idx e) ∧
            gateBody (g (idx e)) = field (q2 e) ∧
            shiftCode (off (idx e)) (g (idx e)) = field 2 ++ field (off (idx e) + q2 e) := by
          cases hg : g (idx e) with
          | rnand ng =>
            exfalso; have hp := e.val.val.property
            dsimp only [idx] at hg; rw [hg] at hp
            change some false = some true at hp
            exact Bool.false_ne_true (Option.some.inj hp)
          | H q =>
            exfalso; have hp := e.val.property
            dsimp only [idx] at hg; rw [hg] at hp
            change some false = some true at hp
            exact Bool.false_ne_true (Option.some.inj hp)
          | T q =>
            dsimp only [q2]; rw [hg]; exact ⟨rfl, rfl, rfl⟩
          | CNOT c t =>
            exfalso; apply e.property
            dsimp only [idx] at hg; rw [hg]; rfl
        have ht1 (e : J20) := (ht e).1
        have ht2 (e : J20) := (ht e).2.1
        have ht3 (e : J20) := (ht e).2.2
        have p1 : BindTM.PC
            (fun e : J20 => field (gateTag (g (idx e)) - 2) ++ S (idx e))
            (fun e : J20 => S (idx e)) := by
          simpa only [ht1] using
            CondTM.remove_flag (fun _ : J20 => false) (fun e : J20 => S (idx e))
        have p2 : BindTM.PC
            (fun e : J20 => S (idx e))
            (fun e : J20 => field (rem (idx e)) ++ field (off (idx e)) ++ field (q2 e) ++
              (rest (idx e) ++ field 2)) := by
          have h := CG.clean_wrap (fun e : J20 => S (idx e)) [] (field 2)
          simpa only [S, ht2, List.nil_append, List.append_assoc] using h
        have p3 : BindTM.PC
            (fun e : J20 => field (rem (idx e)) ++ field (off (idx e)) ++ field (q2 e) ++
              (rest (idx e) ++ field 2))
            (fun e : J20 => Y (idx e)) := by
          have h := shiftFieldAt (fun e : J20 => rem (idx e)) (fun e : J20 => off (idx e)) q2
            (fun e : J20 => rest (idx e) ++ field 2)
          simpa only [Y, ht3, List.append_assoc] using h
        exact BindTM.seqC p1 (BindTM.seqC p2 p3)
    · let J10 := {e : J1 // (field (gateTag (g e.val) - 1) ++ S e.val).head? ≠ some true}
      let idx (e : J10) : ι := e.val.val
      let q1 (e : J10) : ℕ := match g (idx e) with | .H q => q.val | _ => 0
      have hh (e : J10) :
          field (gateTag (g (idx e)) - 1) ++ S (idx e) = false :: S (idx e) ∧
          gateBody (g (idx e)) = field (q1 e) ∧
          shiftCode (off (idx e)) (g (idx e)) = field 1 ++ field (off (idx e) + q1 e) := by
        cases hg : g (idx e) with
        | rnand ng =>
          exfalso; have hp := e.val.property
          dsimp only [idx] at hg; rw [hg] at hp
          change some false = some true at hp
          exact Bool.false_ne_true (Option.some.inj hp)
        | H q =>
          dsimp only [q1]; rw [hg]; exact ⟨rfl, rfl, rfl⟩
        | T q =>
          exfalso; apply e.property
          dsimp only [idx] at hg; rw [hg]; rfl
        | CNOT c t =>
          exfalso; apply e.property
          dsimp only [idx] at hg; rw [hg]; rfl
      have hh1 (e : J10) := (hh e).1
      have hh2 (e : J10) := (hh e).2.1
      have hh3 (e : J10) := (hh e).2.2
      have p1 : BindTM.PC
          (fun e : J10 => field (gateTag (g (idx e)) - 1) ++ S (idx e))
          (fun e : J10 => S (idx e)) := by
        simpa only [hh1] using
          CondTM.remove_flag (fun _ : J10 => false) (fun e : J10 => S (idx e))
      have p2 : BindTM.PC
          (fun e : J10 => S (idx e))
          (fun e : J10 => field (rem (idx e)) ++ field (off (idx e)) ++ field (q1 e) ++
            (rest (idx e) ++ field 1)) := by
        have h := CG.clean_wrap (fun e : J10 => S (idx e)) [] (field 1)
        simpa only [S, hh2, List.nil_append, List.append_assoc] using h
      have p3 : BindTM.PC
          (fun e : J10 => field (rem (idx e)) ++ field (off (idx e)) ++ field (q1 e) ++
            (rest (idx e) ++ field 1))
          (fun e : J10 => Y (idx e)) := by
        have h := shiftFieldAt (fun e : J10 => rem (idx e)) (fun e : J10 => off (idx e)) q1
          (fun e : J10 => rest (idx e) ++ field 1)
        simpa only [Y, hh3, List.append_assoc] using h
      exact BindTM.seqC p1 (BindTM.seqC p2 p3)
  · let J0 := {i : ι // (field (gateTag (g i)) ++ S i).head? ≠ some true}
    let a0 (e : J0) : ℕ := match g e.val with | .rnand ng => ng.a.val | _ => 0
    let b0 (e : J0) : ℕ := match g e.val with | .rnand ng => ng.b.val | _ => 0
    let d0 (e : J0) : ℕ := match g e.val with | .rnand ng => ng.dst.val | _ => 0
    have hrn (e : J0) :
        field (gateTag (g e.val)) ++ S e.val = false :: S e.val ∧
        gateBody (g e.val) = field (a0 e) ++ field (b0 e) ++ field (d0 e) ∧
        shiftCode (off e.val) (g e.val) =
          field 0 ++ field (off e.val + a0 e) ++ field (off e.val + b0 e) ++ field (off e.val + d0 e) := by
      cases hg : g e.val with
      | rnand ng =>
        dsimp only [a0, b0, d0]; rw [hg]; exact ⟨rfl, rfl, rfl⟩
      | H q =>
        exfalso; apply e.property; rw [hg]; rfl
      | T q =>
        exfalso; apply e.property; rw [hg]; rfl
      | CNOT c t =>
        exfalso; apply e.property; rw [hg]; rfl
    have hrn1 (e : J0) := (hrn e).1
    have hrn2 (e : J0) := (hrn e).2.1
    have hrn3 (e : J0) := (hrn e).2.2
    have p1 : BindTM.PC
        (fun e : J0 => field (gateTag (g e.val)) ++ S e.val)
        (fun e : J0 => S e.val) := by
      simpa only [hrn1] using
        CondTM.remove_flag (fun _ : J0 => false) (fun e : J0 => S e.val)
    have p2 : BindTM.PC
        (fun e : J0 => S e.val)
        (fun e : J0 => field (rem e.val) ++ field (off e.val) ++ field (a0 e) ++
          (field (b0 e) ++ field (d0 e) ++ rest e.val ++ field 0)) := by
      have h := CG.clean_wrap (fun e : J0 => S e.val) [] (field 0)
      simpa only [S, hrn2, List.nil_append, List.append_assoc] using h
    have p3 : BindTM.PC
        (fun e : J0 => field (rem e.val) ++ field (off e.val) ++ field (a0 e) ++
          (field (b0 e) ++ field (d0 e) ++ rest e.val ++ field 0))
        (fun e : J0 => field (rem e.val) ++ field (off e.val) ++ field (b0 e) ++
          (field (d0 e) ++ rest e.val ++ field 0 ++ field (off e.val + a0 e))) := by
      simpa only [List.append_assoc] using
        shiftFieldAt (fun e : J0 => rem e.val) (fun e : J0 => off e.val) a0
          (fun e : J0 => field (b0 e) ++ field (d0 e) ++ rest e.val ++ field 0)
    have p4 : BindTM.PC
        (fun e : J0 => field (rem e.val) ++ field (off e.val) ++ field (b0 e) ++
          (field (d0 e) ++ rest e.val ++ field 0 ++ field (off e.val + a0 e)))
        (fun e : J0 => field (rem e.val) ++ field (off e.val) ++ field (d0 e) ++
          (rest e.val ++ field 0 ++ field (off e.val + a0 e) ++ field (off e.val + b0 e))) := by
      simpa only [List.append_assoc] using
        shiftFieldAt (fun e : J0 => rem e.val) (fun e : J0 => off e.val) b0
          (fun e : J0 => field (d0 e) ++ rest e.val ++ field 0 ++ field (off e.val + a0 e))
    have p5 : BindTM.PC
        (fun e : J0 => field (rem e.val) ++ field (off e.val) ++ field (d0 e) ++
          (rest e.val ++ field 0 ++ field (off e.val + a0 e) ++ field (off e.val + b0 e)))
        (fun e : J0 => Y e.val) := by
      simpa only [Y, hrn3, List.append_assoc] using
        shiftFieldAt (fun e : J0 => rem e.val) (fun e : J0 => off e.val) d0
          (fun e : J0 => rest e.val ++ field 0 ++ field (off e.val + a0 e) ++ field (off e.val + b0 e))
    exact BindTM.seqC p1 (BindTM.seqC p2 (BindTM.seqC p3 (BindTM.seqC p4 p5)))

private theorem shiftCode_length_le {w : ℕ} (off : ℕ) (g : QGate w) :
    (shiftCode off g).length ≤ g.code.length + 3 * off := by
  cases g with
  | rnand ng => simp only [shiftCode, QGate.code, Nand.code, List.length_append, Lang.markLen]; omega
  | H q => simp only [shiftCode, QGate.code, List.length_append, Lang.markLen]; omega
  | T q => simp only [shiftCode, QGate.code, List.length_append, Lang.markLen]; omega
  | CNOT c t => simp only [shiftCode, QGate.code, List.length_append, Lang.markLen]; omega

private theorem flatMap_shiftCode_length_le {w : ℕ} (off : ℕ) (gs : List (QGate w)) :
    (gs.flatMap (shiftCode off)).length ≤ (gs.flatMap QGate.code).length + 3 * gs.length * off := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have h1 := shiftCode_length_le off g
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hmul : 3 * (gs.length + 1) * off = 3 * gs.length * off + 3 * off := by ring
    omega

private theorem shiftGatesPC {ι : Type} (w : ι → ℕ) (off : ι → ℕ)
    (gs : ∀ i, List (QGate (w i))) :
    BindTM.PC
      (fun i => field (gs i).length ++ field (off i) ++ (gs i).flatMap QGate.code)
      (fun i => (gs i).flatMap (shiftCode (off i))) := by
  let m (i : ι) : ℕ := (gs i).length
  let r (i : ι) (j : ℕ) : Word :=
    field (off i) ++ ((gs i).drop j).flatMap QGate.code ++ ((gs i).take j).flatMap (shiftCode (off i))
  have hr0 (i : ι) : r i 0 = field (off i) ++ (gs i).flatMap QGate.code := by
    simp [r]
  have hrM (i : ι) : r i (m i) = field (off i) ++ (gs i).flatMap (shiftCode (off i)) := by
    simp [r, m, List.drop_length, List.take_length]
  have hwidth : ∃ b q : ℕ, ∀ i, ∀ j < m i,
      (r i j).length ≤ b * (m i + (r i 0).length + 1) ^ q := by
    refine ⟨4, 2, fun i j hj => ?_⟩
    have hsh := flatMap_shiftCode_length_le (off i) ((gs i).take j)
    have hsplit : (((gs i).take j).flatMap QGate.code).length +
        (((gs i).drop j).flatMap QGate.code).length =
        ((gs i).flatMap QGate.code).length := by
      rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
    have htk : ((gs i).take j).length ≤ m i := by
      rw [List.length_take]; omega
    have hsh2 : (((gs i).take j).flatMap (shiftCode (off i))).length ≤
        (((gs i).take j).flatMap QGate.code).length + 3 * m i * off i := by
      have hm : 3 * ((gs i).take j).length * off i ≤ 3 * m i * off i :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htk)
      omega
    have hrl : (r i j).length = (off i + 1) + (((gs i).drop j).flatMap QGate.code).length +
        (((gs i).take j).flatMap (shiftCode (off i))).length := by
      simp only [r, List.length_append, Lang.markLen]
    have hr0l : (r i 0).length = (off i + 1) + ((gs i).flatMap QGate.code).length := by
      rw [hr0]; simp only [List.length_append, Lang.markLen]
    have hbound : (r i j).length ≤ (r i 0).length + 3 * m i * off i := by omega
    have hoff : off i ≤ (r i 0).length := by omega
    rw [pow_two]
    nlinarith
  have hstep : BindTM.PC
      (fun e : LoopTM.Edge m => field (m e.val.1 - e.val.2) ++ r e.val.1 e.val.2)
      (fun e : LoopTM.Edge m => field (m e.val.1 - e.val.2) ++ r e.val.1 (e.val.2 + 1)) := by
    let gAt (e : LoopTM.Edge m) : QGate (w e.val.1) := (gs e.val.1)[e.val.2]'e.property
    let restAt (e : LoopTM.Edge m) : Word :=
      ((gs e.val.1).drop (e.val.2 + 1)).flatMap QGate.code ++
        ((gs e.val.1).take e.val.2).flatMap (shiftCode (off e.val.1))
    have h1 := shiftOneGate (fun e : LoopTM.Edge m => w e.val.1)
      (fun e => m e.val.1 - e.val.2) (fun e => off e.val.1) gAt restAt
    have hL (e : LoopTM.Edge m) :
        field (m e.val.1 - e.val.2) ++ field (off e.val.1) ++ (gAt e).code ++ restAt e =
          field (m e.val.1 - e.val.2) ++ r e.val.1 e.val.2 := by
      have hd : (gs e.val.1).drop e.val.2 = gAt e :: (gs e.val.1).drop (e.val.2 + 1) :=
        List.drop_eq_getElem_cons e.property
      simp only [r, restAt, hd, List.flatMap_cons, List.append_assoc]
    have hR (e : LoopTM.Edge m) :
        field (m e.val.1 - e.val.2) ++ field (off e.val.1) ++ restAt e ++
            shiftCode (off e.val.1) (gAt e) =
          field (m e.val.1 - e.val.2) ++ r e.val.1 (e.val.2 + 1) := by
      have ht : (gs e.val.1).take (e.val.2 + 1) = (gs e.val.1).take e.val.2 ++ [gAt e] :=
        List.take_succ_eq_append_getElem e.property
      simp only [r, restAt, ht, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
    simpa only [hL, hR] using h1
  have hloop := Lang.countDn m r hwidth hstep
  have hloop' : BindTM.PC
      (fun i => field (gs i).length ++ field (off i) ++ (gs i).flatMap QGate.code)
      (fun i => field (off i) ++ (gs i).flatMap (shiftCode (off i))) := by
    simpa only [m, hr0, hrM, List.append_assoc] using hloop
  exact BindTM.seqC hloop' (Lang.wipe off (fun i => (gs i).flatMap (shiftCode (off i))))

end UniformUtil

namespace QuantumAmp

open PEqualBQP
open PEqualBQP.UniformLanguages
open PairMod
open UniformUtil

private def embedFin {w W : ℕ} (off : ℕ) (h : off + w ≤ W) (q : Fin w) : Fin W :=
  ⟨off + q.val, by omega⟩

private theorem embedFin_inj {w W : ℕ} (off : ℕ) (h : off + w ≤ W) :
    Function.Injective (embedFin off h) := by
  intro a b hab
  apply Fin.ext
  have := congrArg Fin.val hab
  simp only [embedFin] at this
  omega

private def shiftNand {w W : ℕ} (off : ℕ) (h : off + w ≤ W) (g : Nand w) : Nand W :=
  ⟨embedFin off h g.a, embedFin off h g.b, embedFin off h g.dst,
    fun heq => g.a_ne (embedFin_inj off h heq),
    fun heq => g.b_ne (embedFin_inj off h heq)⟩

private def shiftGate {w W : ℕ} (off : ℕ) (h : off + w ≤ W) : QGate w → QGate W
  | .rnand g => .rnand (shiftNand off h g)
  | .H q => .H (embedFin off h q)
  | .T q => .T (embedFin off h q)
  | .CNOT c t => .CNOT (embedFin off h c) (embedFin off h t)

private theorem shiftGate_code {w W : ℕ} (off : ℕ) (h : off + w ≤ W) (g : QGate w) :
    (shiftGate off h g).code = shiftCode off g := by
  cases g <;> rfl

private theorem shiftCode_zero {w : ℕ} (g : QGate w) : shiftCode 0 g = g.code := by
  cases g <;> simp [shiftCode, QGate.code, Nand.code]

private theorem flatMap_shiftGate_code {w W : ℕ} (off : ℕ) (h : off + w ≤ W) (gs : List (QGate w)) :
    (gs.map (shiftGate off h)).flatMap QGate.code = gs.flatMap (shiftCode off) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, List.flatMap_cons, shiftGate_code, ih]

private theorem flatMap_shiftCode_zero {w : ℕ} (gs : List (QGate w)) :
    gs.flatMap (shiftCode 0) = gs.flatMap QGate.code := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.flatMap_cons, shiftCode_zero, ih]

private def sliceBlock {w W : ℕ} (off : ℕ) (h : off + w ≤ W) (y : Bits W) : Bits w :=
  fun i => y (embedFin off h i)

private theorem word_getElem_congr (x : Word) (i j : ℕ) (hi : i < x.length) (hj : j < x.length)
    (heq : i = j) : x[i] = x[j] := by
  subst heq; rfl

private theorem onQubit_mulVec {w : ℕ} (q : Fin w) (U : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Amp w)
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

private theorem onQubit_X {w : ℕ} (q : Fin w) (ψ : Amp w) (y : Bits w) :
    (onQubit q matX).mulVec ψ y = ψ (Function.update y q (1 - y q)) := by
  rw [onQubit_mulVec]
  have h2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
  rcases h2 (y q) with h | h <;> simp [h, matX]

private theorem rnand_mulVec {W : ℕ} (g : Nand W) (ψ : Amp W) (y : Bits W) :
    (QGate.rnand g).mat.mulVec ψ y = ψ (g.toggle y) := by
  classical
  simp only [QGate.mat, Matrix.mulVec, dotProduct, Matrix.of_apply, ket, Nand.perm,
    Function.Involutive.coe_toPerm]
  rw [Finset.sum_eq_single (g.toggle y)]
  · simp [g.toggle_involutive y]
  · intro x _ hxf
    have : y ≠ g.toggle x := fun h => hxf (by rw [h, g.toggle_involutive x])
    simp [this]
  · simp

private def cnotFn {W : ℕ} (c t : Fin W) (x : Bits W) : Bits W :=
  if c = t ∨ x c = 0 then x else Function.update x t (1 - x t)

private theorem cnotFn_involutive {W : ℕ} (c t : Fin W) :
    Function.Involutive (cnotFn c t) := by
  intro x
  by_cases h : c = t ∨ x c = 0
  · simp [cnotFn, h]
  · obtain ⟨hc, hx⟩ := not_or.mp h
    have h2 : ∀ b : Fin 2, 1 - (1 - b) = b := by decide
    funext i
    by_cases hi : i = t <;> simp [cnotFn, hc, hx, hi, h2]

private theorem cnot_mulVec {W : ℕ} (c t : Fin W) (ψ : Amp W) (y : Bits W) :
    (QGate.CNOT c t).mat.mulVec ψ y = ψ (cnotFn c t y) := by
  classical
  by_cases hct : c = t
  · have hid : (QGate.CNOT c t).mat.mulVec ψ y = ψ y := by
      simp only [QGate.mat, Gate.mat, controlled, Matrix.mulVec, dotProduct, Matrix.of_apply,
        if_pos hct]
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hxy
        have hyx : y ≠ x := Ne.symm hxy
        simp [hyx]
      · simp
    rw [hid]
    simp [cnotFn, hct]
  · by_cases hyc : y c = 0
    · have hid : (QGate.CNOT c t).mat.mulVec ψ y = ψ y := by
        simp only [QGate.mat, Gate.mat, controlled, Matrix.mulVec, dotProduct, Matrix.of_apply,
          if_neg hct, if_pos hyc]
        rw [Finset.sum_eq_single y]
        · simp
        · intro x _ hxy
          have hyx : y ≠ x := Ne.symm hxy
          simp [hyx]
        · simp
      rw [hid]
      simp [cnotFn, hyc]
    · have hrow : (QGate.CNOT c t).mat.mulVec ψ y = (onQubit t matX).mulVec ψ y := by
        simp only [QGate.mat, Gate.mat, controlled, onQubit, Matrix.mulVec, dotProduct,
          Matrix.of_apply, if_neg hct, if_neg hyc]
      rw [hrow, onQubit_X]
      simp [cnotFn, hct, hyc]

private theorem cnot_ket {W : ℕ} (c t : Fin W) (x : Bits W) :
    (QGate.CNOT c t).mat.mulVec (ket x) = ket (cnotFn c t x) := by
  funext y
  rw [cnot_mulVec]
  simp only [ket]
  have hiff : cnotFn c t y = x ↔ y = cnotFn c t x :=
    ⟨fun h => by rw [← h, cnotFn_involutive c t], fun h => by rw [h, cnotFn_involutive c t]⟩
  by_cases hy : y = cnotFn c t x
  · rw [if_pos (hiff.mpr hy), if_pos hy]
  · rw [if_neg (mt hiff.mp hy), if_neg hy]

private theorem runQ_append {w : ℕ} (l₁ l₂ : List (QGate w)) (ψ : Amp w) :
    runQ (l₁ ++ l₂) ψ = runQ l₂ (runQ l₁ ψ) := by
  unfold runQ; rw [List.foldl_append]

private theorem sliceBlock_update {w W : ℕ} (off : ℕ) (h : off + w ≤ W)
    (y : Bits W) (q : Fin w) (b : Fin 2) :
    sliceBlock off h (Function.update y (embedFin off h q) b) =
      Function.update (sliceBlock off h y) q b := by
  funext i
  by_cases hi : i = q
  · subst hi; simp [sliceBlock]
  · have hi' : embedFin off h i ≠ embedFin off h q := fun heq => hi (embedFin_inj off h heq)
    simp [sliceBlock, hi, hi']

private theorem rho_update_inBlock {w W : ℕ} (off : ℕ) (h : off + w ≤ W)
    (ρ : Bits W → ℂ)
    (hρ : ∀ y z : Bits W, (∀ j : Fin W, (j.val < off ∨ off + w ≤ j.val) → y j = z j) → ρ y = ρ z)
    (y : Bits W) (q : Fin w) (b : Fin 2) :
    ρ (Function.update y (embedFin off h q) b) = ρ y := by
  apply hρ
  intro j hj
  have hne : j ≠ embedFin off h q := by
    intro heq
    have := congrArg Fin.val heq
    simp only [embedFin] at this
    omega
  simp [hne]

private theorem shiftGate_mulVec_factor {w W : ℕ} (off : ℕ) (h : off + w ≤ W)
    (g : QGate w) (φ : Amp w) (ρ : Bits W → ℂ)
    (hρ : ∀ y z : Bits W, (∀ j : Fin W, (j.val < off ∨ off + w ≤ j.val) → y j = z j) → ρ y = ρ z) :
    (shiftGate off h g).mat.mulVec (fun y => φ (sliceBlock off h y) * ρ y) =
      fun y => (g.mat.mulVec φ) (sliceBlock off h y) * ρ y := by
  cases g with
  | H q =>
    funext y
    change (onQubit (embedFin off h q) matH).mulVec (fun z => φ (sliceBlock off h z) * ρ z) y =
      ((onQubit q matH).mulVec φ) (sliceBlock off h y) * ρ y
    rw [onQubit_mulVec, onQubit_mulVec]
    rw [sliceBlock_update, sliceBlock_update,
        rho_update_inBlock off h ρ hρ y q 0, rho_update_inBlock off h ρ hρ y q 1]
    change matH (sliceBlock off h y q) 0 * (φ (Function.update (sliceBlock off h y) q 0) * ρ y) +
        matH (sliceBlock off h y q) 1 * (φ (Function.update (sliceBlock off h y) q 1) * ρ y) = _
    ring
  | T q =>
    funext y
    change (onQubit (embedFin off h q) matT).mulVec (fun z => φ (sliceBlock off h z) * ρ z) y =
      ((onQubit q matT).mulVec φ) (sliceBlock off h y) * ρ y
    rw [onQubit_mulVec, onQubit_mulVec]
    rw [sliceBlock_update, sliceBlock_update,
        rho_update_inBlock off h ρ hρ y q 0, rho_update_inBlock off h ρ hρ y q 1]
    change matT (sliceBlock off h y q) 0 * (φ (Function.update (sliceBlock off h y) q 0) * ρ y) +
        matT (sliceBlock off h y q) 1 * (φ (Function.update (sliceBlock off h y) q 1) * ρ y) = _
    ring
  | rnand ng =>
    funext y
    change (QGate.rnand (shiftNand off h ng)).mat.mulVec (fun z => φ (sliceBlock off h z) * ρ z) y =
      ((QGate.rnand ng).mat.mulVec φ) (sliceBlock off h y) * ρ y
    rw [rnand_mulVec, rnand_mulVec]
    have hsl : sliceBlock off h ((shiftNand off h ng).toggle y) = ng.toggle (sliceBlock off h y) := by
      simp only [Nand.toggle, Nand.value, shiftNand]
      rw [sliceBlock_update]
      rfl
    have hro : ρ ((shiftNand off h ng).toggle y) = ρ y := by
      simp only [Nand.toggle, shiftNand]
      exact rho_update_inBlock off h ρ hρ y ng.dst _
    rw [hsl, hro]
  | CNOT c t =>
    funext y
    change (QGate.CNOT (embedFin off h c) (embedFin off h t)).mat.mulVec
        (fun z => φ (sliceBlock off h z) * ρ z) y =
      ((QGate.CNOT c t).mat.mulVec φ) (sliceBlock off h y) * ρ y
    rw [cnot_mulVec, cnot_mulVec]
    by_cases hct : c = t ∨ sliceBlock off h y c = 0
    · have hct' : embedFin off h c = embedFin off h t ∨ y (embedFin off h c) = 0 := by
        rcases hct with rfl | h0
        · exact Or.inl rfl
        · exact Or.inr h0
      simp only [cnotFn, if_pos hct, if_pos hct']
    · have hct' : ¬ (embedFin off h c = embedFin off h t ∨ y (embedFin off h c) = 0) := by
        rintro (heq | h0)
        · exact hct (Or.inl (embedFin_inj off h heq))
        · exact hct (Or.inr h0)
      simp only [cnotFn, if_neg hct, if_neg hct']
      rw [sliceBlock_update, rho_update_inBlock off h ρ hρ y t]
      rfl

private theorem runQ_shift_factor {w W : ℕ} (off : ℕ) (h : off + w ≤ W)
    (gs : List (QGate w)) (φ : Amp w) (ρ : Bits W → ℂ)
    (hρ : ∀ y z : Bits W, (∀ j : Fin W, (j.val < off ∨ off + w ≤ j.val) → y j = z j) → ρ y = ρ z) :
    runQ (gs.map (shiftGate off h)) (fun y => φ (sliceBlock off h y) * ρ y) =
      fun y => runQ gs φ (sliceBlock off h y) * ρ y := by
  induction gs generalizing φ with
  | nil => rfl
  | cons g gs ih =>
    change runQ (gs.map (shiftGate off h)) ((shiftGate off h g).mat.mulVec _) = _
    rw [shiftGate_mulVec_factor off h g φ ρ hρ]
    exact ih (g.mat.mulVec φ)

private def fanoutGatesAux {W : ℕ} (off : ℕ) : ∀ (k : ℕ), k ≤ off → off + k ≤ W → List (QGate W)
  | 0, _, _ => []
  | k + 1, hk, hW =>
      fanoutGatesAux off k (by omega) (by omega) ++
        [QGate.CNOT ⟨k, by omega⟩ ⟨off + k, by omega⟩]

private theorem fanoutGatesAux_length {W : ℕ} (off : ℕ) (k : ℕ) (hk : k ≤ off) (hW : off + k ≤ W) :
    (fanoutGatesAux off k hk hW).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [fanoutGatesAux, ih]

private theorem fanoutGatesAux_code {W : ℕ} (off : ℕ) (k : ℕ) (hk : k ≤ off) (hW : off + k ≤ W) :
    (fanoutGatesAux off k hk hW).flatMap QGate.code =
      (List.range k).flatMap (fun j => cnotCode j off) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [fanoutGatesAux, List.range_succ, List.flatMap_append, ih, QGate.code, cnotCode]

private theorem runQ_fanoutGatesAux {W : ℕ} (off : ℕ) (k : ℕ) (hk : k ≤ off) (hW : off + k ≤ W)
    (b : Bits W) (hzero : ∀ j : Fin W, off ≤ j.val → j.val < off + k → b j = 0) :
    runQ (fanoutGatesAux off k hk hW) (ket b) =
      ket (fun j : Fin W =>
        if h : off ≤ j.val ∧ j.val < off + k then b ⟨j.val - off, by omega⟩ else b j) := by
  induction k with
  | zero =>
    simp only [fanoutGatesAux, runQ, List.foldl_nil]
    congr 1
    funext j
    rw [dif_neg (by omega)]
  | succ k ih =>
    simp only [fanoutGatesAux]
    rw [runQ_append, ih (by omega) (by omega) (fun j h1 h2 => hzero j h1 (by omega))]
    change (QGate.CNOT ⟨k, by omega⟩ ⟨off + k, by omega⟩).mat.mulVec (ket _) = _
    rw [cnot_ket]
    congr 1
    funext j
    have hne : (⟨k, by omega⟩ : Fin W) ≠ ⟨off + k, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    have hctrl : (fun i : Fin W =>
        if h : off ≤ i.val ∧ i.val < off + k then b ⟨i.val - off, by omega⟩ else b i)
        ⟨k, by omega⟩ = b ⟨k, by omega⟩ := by
      dsimp only
      rw [dif_neg (by omega)]
    have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    by_cases hj : j = ⟨off + k, by omega⟩
    · subst hj
      have hcond : off ≤ off + k ∧ off + k < off + (k + 1) := by omega
      rw [dif_pos hcond]
      have hsub : (⟨off + k - off, by omega⟩ : Fin W) = ⟨k, by omega⟩ := by
        apply Fin.ext; simp
      rw [hsub]
      have htgt0 : (fun i : Fin W =>
          if h : off ≤ i.val ∧ i.val < off + k then b ⟨i.val - off, by omega⟩ else b i)
          ⟨off + k, by omega⟩ = 0 := by
        dsimp only
        rw [dif_neg (by omega)]
        exact hzero ⟨off + k, by omega⟩ (by simp) (by simp)
      rcases h2 (b ⟨k, by omega⟩) with hb0 | hb1
      · unfold cnotFn
        rw [hctrl, hb0]
        simp [htgt0]
        exact hzero ⟨off + k, by omega⟩ (by simp) (by simp)
      · unfold cnotFn
        rw [hctrl, hb1, ite_eq_right (fun h => by rcases h with h | h; exact hne h; exact absurd h (by decide))]
        simp [htgt0]
        exact hzero ⟨off + k, by omega⟩ (by simp) (by simp)
    · have hjval : j.val ≠ off + k := fun h => hj (Fin.ext h)
      have hc : cnotFn ⟨k, by omega⟩ ⟨off + k, by omega⟩
          (fun i : Fin W =>
            if h : off ≤ i.val ∧ i.val < off + k then b ⟨i.val - off, by omega⟩ else b i) j =
          (if h : off ≤ j.val ∧ j.val < off + k then b ⟨j.val - off, by omega⟩ else b j) := by
        unfold cnotFn
        by_cases hcond : (⟨k, by omega⟩ : Fin W) = ⟨off + k, by omega⟩ ∨
            (fun i : Fin W =>
              if h : off ≤ i.val ∧ i.val < off + k then b ⟨i.val - off, by omega⟩ else b i)
              ⟨k, by omega⟩ = 0
        · simp only [hcond, ite_true]
        · simp only [hcond, ite_false, Function.update_of_ne hj]
      rw [hc]
      by_cases h1 : off ≤ j.val ∧ j.val < off + k
      · rw [dif_pos h1, dif_pos (by omega)]
      · rw [dif_neg h1, dif_neg (by omega)]

private def nandsPerm {W : ℕ} : List (Nand W) → Equiv.Perm (Bits W)
  | [] => Equiv.refl _
  | g :: gs => g.perm.trans (nandsPerm gs)

private theorem nand_perm_symm_apply {W : ℕ} (g : Nand W) (x : Bits W) :
    g.perm.symm x = g.toggle x := by
  apply g.perm.injective
  rw [Equiv.apply_symm_apply]
  exact (g.toggle_involutive x).symm

private theorem runQ_rnands {W : ℕ} (L : List (Nand W)) (ψ : Amp W) :
    runQ (L.map QGate.rnand) ψ = fun y => ψ ((nandsPerm L).symm y) := by
  induction L generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change runQ (gs.map QGate.rnand) ((QGate.rnand g).mat.mulVec ψ) = _
    rw [ih]
    funext y
    rw [rnand_mulVec]
    change ψ (g.toggle ((nandsPerm gs).symm y)) = ψ (g.perm.symm ((nandsPerm gs).symm y))
    rw [nand_perm_symm_apply]

private theorem toggle_at_dst {W : ℕ} (g : Nand W) (x : Bits W) :
    g.toggle x g.dst = x g.dst + (1 - x g.a * x g.b) := by
  simp [Nand.toggle, Nand.value]

private theorem toggle_at_ne {W : ℕ} (g : Nand W) (x : Bits W) {j : Fin W} (h : j.val ≠ g.dst.val) :
    g.toggle x j = x j := by
  have hj : j ≠ g.dst := fun heq => h (congrArg Fin.val heq)
  simp [Nand.toggle, hj]

private def majNands {W : ℕ} (w : ℕ) (o : Fin w) (hW : 3 * w + 6 ≤ W) : List (Nand W) :=
  let a0 : Fin W := ⟨o.val, by omega⟩
  let a1 : Fin W := ⟨w + o.val, by omega⟩
  let a2 : Fin W := ⟨2 * w + o.val, by omega⟩
  let u0 : Fin W := ⟨3 * w, by omega⟩
  let u1 : Fin W := ⟨3 * w + 1, by omega⟩
  let u2 : Fin W := ⟨3 * w + 2, by omega⟩
  let u3 : Fin W := ⟨3 * w + 3, by omega⟩
  let u4 : Fin W := ⟨3 * w + 4, by omega⟩
  let u5 : Fin W := ⟨3 * w + 5, by omega⟩
  [ ⟨a0, a1, u0, fun h => by have := congrArg Fin.val h; dsimp only [a0, u0] at this; omega,
                 fun h => by have := congrArg Fin.val h; dsimp only [a1, u0] at this; omega⟩,
    ⟨a0, a2, u1, fun h => by have := congrArg Fin.val h; dsimp only [a0, u1] at this; omega,
                 fun h => by have := congrArg Fin.val h; dsimp only [a2, u1] at this; omega⟩,
    ⟨a1, a2, u2, fun h => by have := congrArg Fin.val h; dsimp only [a1, u2] at this; omega,
                 fun h => by have := congrArg Fin.val h; dsimp only [a2, u2] at this; omega⟩,
    ⟨u0, u1, u3, fun h => by have := congrArg Fin.val h; dsimp only [u0, u3] at this; omega,
                 fun h => by have := congrArg Fin.val h; dsimp only [u1, u3] at this; omega⟩,
    ⟨u3, u3, u4, fun h => by have := congrArg Fin.val h; dsimp only [u3, u4] at this; omega,
                 fun h => by have := congrArg Fin.val h; dsimp only [u3, u4] at this; omega⟩,
    ⟨u4, u2, u5, fun h => by have := congrArg Fin.val h; dsimp only [u4, u5] at this; omega,
                 fun h => by have := congrArg Fin.val h; dsimp only [u2, u5] at this; omega⟩ ]

private def majCode (w o : ℕ) : Word :=
  [0, o, w + o, 3 * w,
   0, o, 2 * w + o, 3 * w + 1,
   0, w + o, 2 * w + o, 3 * w + 2,
   0, 3 * w, 3 * w + 1, 3 * w + 3,
   0, 3 * w + 3, 3 * w + 3, 3 * w + 4,
   0, 3 * w + 4, 3 * w + 2, 3 * w + 5].flatMap field

private theorem majNands_length {W : ℕ} (w : ℕ) (o : Fin w) (hW : 3 * w + 6 ≤ W) :
    (majNands w o hW).length = 6 := rfl

private theorem majNands_code {W : ℕ} (w : ℕ) (o : Fin w) (hW : 3 * w + 6 ≤ W) :
    ((majNands w o hW).map QGate.rnand).flatMap QGate.code = majCode w o.val := by
  simp [majNands, majCode, QGate.code, Nand.code, List.append_assoc]

private theorem maj_nand_eval (b0 b1 b2 : Fin 2) :
    let t0 := 1 - b0 * b1
    let t1 := 1 - b0 * b2
    let t2 := 1 - b1 * b2
    let t3 := 1 - t0 * t1
    let t4 := 1 - t3 * t3
    (1 - t4 * t2 = 1) ↔
      ((b0 = 1 ∧ b1 = 1) ∨ (b0 = 1 ∧ b2 = 1) ∨ (b1 = 1 ∧ b2 = 1)) := by
  revert b0 b1 b2; decide

private theorem majNands_eval {W : ℕ} (w : ℕ) (o : Fin w) (hW : 3 * w + 6 ≤ W)
    (z : Bits W) (hz : ∀ r : Fin 6, z ⟨3 * w + r.val, by omega⟩ = 0) :
    (nandsPerm (majNands w o hW) z) ⟨3 * w + 5, by omega⟩ = 1 ↔
      ((z ⟨o.val, by omega⟩ = 1 ∧ z ⟨w + o.val, by omega⟩ = 1) ∨
       (z ⟨o.val, by omega⟩ = 1 ∧ z ⟨2 * w + o.val, by omega⟩ = 1) ∨
       (z ⟨w + o.val, by omega⟩ = 1 ∧ z ⟨2 * w + o.val, by omega⟩ = 1)) := by
  let a0 : Fin W := ⟨o.val, by omega⟩
  let a1 : Fin W := ⟨w + o.val, by omega⟩
  let a2 : Fin W := ⟨2 * w + o.val, by omega⟩
  let u0 : Fin W := ⟨3 * w, by omega⟩
  let u1 : Fin W := ⟨3 * w + 1, by omega⟩
  let u2 : Fin W := ⟨3 * w + 2, by omega⟩
  let u3 : Fin W := ⟨3 * w + 3, by omega⟩
  let u4 : Fin W := ⟨3 * w + 4, by omega⟩
  let u5 : Fin W := ⟨3 * w + 5, by omega⟩
  let g0 : Nand W := ⟨a0, a1, u0,
    fun h => by have := congrArg Fin.val h; dsimp only [a0, u0] at this; omega,
    fun h => by have := congrArg Fin.val h; dsimp only [a1, u0] at this; omega⟩
  let g1 : Nand W := ⟨a0, a2, u1,
    fun h => by have := congrArg Fin.val h; dsimp only [a0, u1] at this; omega,
    fun h => by have := congrArg Fin.val h; dsimp only [a2, u1] at this; omega⟩
  let g2 : Nand W := ⟨a1, a2, u2,
    fun h => by have := congrArg Fin.val h; dsimp only [a1, u2] at this; omega,
    fun h => by have := congrArg Fin.val h; dsimp only [a2, u2] at this; omega⟩
  let g3 : Nand W := ⟨u0, u1, u3,
    fun h => by have := congrArg Fin.val h; dsimp only [u0, u3] at this; omega,
    fun h => by have := congrArg Fin.val h; dsimp only [u1, u3] at this; omega⟩
  let g4 : Nand W := ⟨u3, u3, u4,
    fun h => by have := congrArg Fin.val h; dsimp only [u3, u4] at this; omega,
    fun h => by have := congrArg Fin.val h; dsimp only [u3, u4] at this; omega⟩
  let g5 : Nand W := ⟨u4, u2, u5,
    fun h => by have := congrArg Fin.val h; dsimp only [u4, u5] at this; omega,
    fun h => by have := congrArg Fin.val h; dsimp only [u2, u5] at this; omega⟩
  have hperm : nandsPerm (majNands w o hW) z =
      g5.toggle (g4.toggle (g3.toggle (g2.toggle (g1.toggle (g0.toggle z))))) := rfl
  rw [hperm]
  have hu0 : z u0 = 0 := hz ⟨0, by omega⟩
  have hu1 : z u1 = 0 := hz ⟨1, by omega⟩
  have hu2 : z u2 = 0 := hz ⟨2, by omega⟩
  have hu3 : z u3 = 0 := hz ⟨3, by omega⟩
  have hu4 : z u4 = 0 := hz ⟨4, by omega⟩
  have hu5 : z u5 = 0 := hz ⟨5, by omega⟩
  let z1 := g0.toggle z
  let z2 := g1.toggle z1
  let z3 := g2.toggle z2
  let z4 := g3.toggle z3
  let z5 := g4.toggle z4
  let z6 := g5.toggle z5
  have h1_u0 : z1 u0 = 1 - z a0 * z a1 := by
    have h := toggle_at_dst g0 z
    change z1 u0 = z u0 + (1 - z a0 * z a1) at h
    rw [h, hu0, zero_add]
  have h1_a0 : z1 a0 = z a0 := toggle_at_ne g0 z (by dsimp [a0, g0, u0]; omega)
  have h1_a1 : z1 a1 = z a1 := toggle_at_ne g0 z (by dsimp [a1, g0, u0]; omega)
  have h1_a2 : z1 a2 = z a2 := toggle_at_ne g0 z (by dsimp [a2, g0, u0]; omega)
  have h1_u1 : z1 u1 = 0 := (toggle_at_ne g0 z (by dsimp [u1, g0, u0]; omega)).trans hu1
  have h1_u2 : z1 u2 = 0 := (toggle_at_ne g0 z (by dsimp [u2, g0, u0]; omega)).trans hu2
  have h1_u3 : z1 u3 = 0 := (toggle_at_ne g0 z (by dsimp [u3, g0, u0]; omega)).trans hu3
  have h1_u4 : z1 u4 = 0 := (toggle_at_ne g0 z (by dsimp [u4, g0, u0]; omega)).trans hu4
  have h1_u5 : z1 u5 = 0 := (toggle_at_ne g0 z (by dsimp [u5, g0, u0]; omega)).trans hu5
  have h2_u1 : z2 u1 = 1 - z a0 * z a2 := by
    have h := toggle_at_dst g1 z1
    change z2 u1 = z1 u1 + (1 - z1 a0 * z1 a2) at h
    rw [h, h1_u1, h1_a0, h1_a2, zero_add]
  have h2_u0 : z2 u0 = z1 u0 := toggle_at_ne g1 z1 (by dsimp [u0, g1, u1]; omega)
  have h2_a1 : z2 a1 = z a1 := (toggle_at_ne g1 z1 (by dsimp [a1, g1, u1]; omega)).trans h1_a1
  have h2_a2 : z2 a2 = z a2 := (toggle_at_ne g1 z1 (by dsimp [a2, g1, u1]; omega)).trans h1_a2
  have h2_u2 : z2 u2 = 0 := (toggle_at_ne g1 z1 (by dsimp [u2, g1, u1]; omega)).trans h1_u2
  have h2_u3 : z2 u3 = 0 := (toggle_at_ne g1 z1 (by dsimp [u3, g1, u1]; omega)).trans h1_u3
  have h2_u4 : z2 u4 = 0 := (toggle_at_ne g1 z1 (by dsimp [u4, g1, u1]; omega)).trans h1_u4
  have h2_u5 : z2 u5 = 0 := (toggle_at_ne g1 z1 (by dsimp [u5, g1, u1]; omega)).trans h1_u5
  have h3_u2 : z3 u2 = 1 - z a1 * z a2 := by
    have h := toggle_at_dst g2 z2
    change z3 u2 = z2 u2 + (1 - z2 a1 * z2 a2) at h
    rw [h, h2_u2, h2_a1, h2_a2, zero_add]
  have h3_u0 : z3 u0 = z1 u0 := (toggle_at_ne g2 z2 (by dsimp [u0, g2, u2]; omega)).trans h2_u0
  have h3_u1 : z3 u1 = z2 u1 := toggle_at_ne g2 z2 (by dsimp [u1, g2, u2]; omega)
  have h3_u3 : z3 u3 = 0 := (toggle_at_ne g2 z2 (by dsimp [u3, g2, u2]; omega)).trans h2_u3
  have h3_u4 : z3 u4 = 0 := (toggle_at_ne g2 z2 (by dsimp [u4, g2, u2]; omega)).trans h2_u4
  have h3_u5 : z3 u5 = 0 := (toggle_at_ne g2 z2 (by dsimp [u5, g2, u2]; omega)).trans h2_u5
  have h4_u3 : z4 u3 = 1 - z1 u0 * z2 u1 := by
    have h := toggle_at_dst g3 z3
    change z4 u3 = z3 u3 + (1 - z3 u0 * z3 u1) at h
    rw [h, h3_u3, h3_u0, h3_u1, zero_add]
  have h4_u2 : z4 u2 = z3 u2 := toggle_at_ne g3 z3 (by dsimp [u2, g3, u3]; omega)
  have h4_u4 : z4 u4 = 0 := (toggle_at_ne g3 z3 (by dsimp [u4, g3, u3]; omega)).trans h3_u4
  have h4_u5 : z4 u5 = 0 := (toggle_at_ne g3 z3 (by dsimp [u5, g3, u3]; omega)).trans h3_u5
  have h5_u4 : z5 u4 = 1 - z4 u3 * z4 u3 := by
    have h := toggle_at_dst g4 z4
    change z5 u4 = z4 u4 + (1 - z4 u3 * z4 u3) at h
    rw [h, h4_u4, zero_add]
  have h5_u2 : z5 u2 = z3 u2 := (toggle_at_ne g4 z4 (by dsimp [u2, g4, u4]; omega)).trans h4_u2
  have h5_u5 : z5 u5 = 0 := (toggle_at_ne g4 z4 (by dsimp [u5, g4, u4]; omega)).trans h4_u5
  have h6_u5 : z6 u5 = 1 - z5 u4 * z3 u2 := by
    have h := toggle_at_dst g5 z5
    change z6 u5 = z5 u5 + (1 - z5 u4 * z5 u2) at h
    rw [h, h5_u5, h5_u2, zero_add]
  change z6 u5 = 1 ↔ _
  rw [h6_u5, h5_u4, h4_u3, h3_u2, h2_u1, h1_u0]
  exact maj_nand_eval (z a0) (z a1) (z a2)

private def split3Equiv (w W : ℕ) (hW : W = 3 * w + 6) :
    Bits W ≃ Bits w × Bits w × Bits w × Bits 6 where
  toFun z :=
    (sliceBlock 0 (by omega) z,
     sliceBlock w (by omega) z,
     sliceBlock (2 * w) (by omega) z,
     sliceBlock (3 * w) (by omega) z)
  invFun p j :=
    if h0 : j.val < w then p.1 ⟨j.val, h0⟩
    else if h1 : j.val < 2 * w then p.2.1 ⟨j.val - w, by omega⟩
    else if h2 : j.val < 3 * w then p.2.2.1 ⟨j.val - 2 * w, by omega⟩
    else p.2.2.2 ⟨j.val - 3 * w, by omega⟩
  left_inv z := by
    funext j
    by_cases h0 : j.val < w
    · dsimp only
      rw [dif_pos h0]
      exact congrArg z (Fin.ext (by dsimp [embedFin]; omega))
    · by_cases h1 : j.val < 2 * w
      · dsimp only
        rw [dif_neg h0, dif_pos h1]
        exact congrArg z (Fin.ext (by dsimp [embedFin]; omega))
      · by_cases h2 : j.val < 3 * w
        · dsimp only
          rw [dif_neg h0, dif_neg h1, dif_pos h2]
          exact congrArg z (Fin.ext (by dsimp [embedFin]; omega))
        · dsimp only
          rw [dif_neg h0, dif_neg h1, dif_neg h2]
          exact congrArg z (Fin.ext (by dsimp [embedFin]; omega))
  right_inv p := by
    rcases p with ⟨y0, y1, y2, u⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext i
      dsimp only [sliceBlock]
      rw [dif_pos (by dsimp [embedFin]; omega)]
      exact congrArg y0 (Fin.ext (by dsimp [embedFin]; omega))
    · funext i
      dsimp only [sliceBlock]
      rw [dif_neg (by dsimp [embedFin]; omega), dif_pos (by dsimp [embedFin]; omega)]
      exact congrArg y1 (Fin.ext (by dsimp [embedFin]; omega))
    · funext i
      dsimp only [sliceBlock]
      rw [dif_neg (by dsimp [embedFin]; omega), dif_neg (by dsimp [embedFin]; omega),
          dif_pos (by dsimp [embedFin]; omega)]
      exact congrArg y2 (Fin.ext (by dsimp [embedFin]; omega))
    · funext i
      dsimp only [sliceBlock]
      rw [dif_neg (by dsimp [embedFin]; omega), dif_neg (by dsimp [embedFin]; omega),
          dif_neg (by dsimp [embedFin]; omega)]
      exact congrArg u (Fin.ext (by dsimp [embedFin]; omega))

private theorem split3_symm_slice0 {w W : ℕ} (hW : W = 3 * w + 6)
    (y0 y1 y2 : Bits w) (u : Bits 6) :
    sliceBlock 0 (by omega) ((split3Equiv w W hW).symm (y0, y1, y2, u)) = y0 :=
  congrArg Prod.fst ((split3Equiv w W hW).apply_symm_apply (y0, y1, y2, u))

private theorem split3_symm_slice1 {w W : ℕ} (hW : W = 3 * w + 6)
    (y0 y1 y2 : Bits w) (u : Bits 6) :
    sliceBlock w (by omega) ((split3Equiv w W hW).symm (y0, y1, y2, u)) = y1 :=
  congrArg (fun p => p.2.1) ((split3Equiv w W hW).apply_symm_apply (y0, y1, y2, u))

private theorem split3_symm_slice2 {w W : ℕ} (hW : W = 3 * w + 6)
    (y0 y1 y2 : Bits w) (u : Bits 6) :
    sliceBlock (2 * w) (by omega) ((split3Equiv w W hW).symm (y0, y1, y2, u)) = y2 :=
  congrArg (fun p => p.2.2.1) ((split3Equiv w W hW).apply_symm_apply (y0, y1, y2, u))

private theorem split3_symm_slice3 {w W : ℕ} (hW : W = 3 * w + 6)
    (y0 y1 y2 : Bits w) (u : Bits 6) :
    sliceBlock (3 * w) (by omega) ((split3Equiv w W hW).symm (y0, y1, y2, u)) = u :=
  congrArg (fun p => p.2.2.2) ((split3Equiv w W hW).apply_symm_apply (y0, y1, y2, u))

private def ind (b : Fin 2) : ℝ := if b = 1 then 1 else 0

private theorem ind_maj (a b c : Fin 2) :
    (if (a = 1 ∧ b = 1) ∨ (a = 1 ∧ c = 1) ∨ (b = 1 ∧ c = 1) then (1 : ℝ) else 0) =
      ind a * ind b + ind a * ind c + ind b * ind c - 2 * (ind a * ind b * ind c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [ind] <;> norm_num

private theorem normSq_mul' (a b : ℂ) :
    Complex.normSq (a * b) = Complex.normSq a * Complex.normSq b := by
  simp [Complex.normSq_apply]; ring

private theorem double_sum_factor {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : β → ℝ) :
    (∑ x : α, ∑ y : β, f x * g y) = (∑ x : α, f x) * (∑ y : β, g y) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]

private theorem triple_sum_factor {α : Type*} [Fintype α] (f g h : α → ℝ) :
    (∑ x : α, ∑ y : α, ∑ z : α, f x * g y * h z) =
      (∑ x : α, f x) * (∑ y : α, g y) * (∑ z : α, h z) := by
  rw [← double_sum_factor f g, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.mul_sum]

private def amp3 {n : ℕ} (C : Program QGate n) : Program QGate n :=
  let w := n + C.ancillas
  let anc := 2 * n + 3 * C.ancillas + 6
  { ancillas := anc
    output := ⟨3 * w + 5, by omega⟩
    gates :=
      fanoutGatesAux w n (by omega) (by omega) ++
      fanoutGatesAux (2 * w) n (by omega) (by omega) ++
      C.gates.map (shiftGate 0 (by omega)) ++
      C.gates.map (shiftGate w (by omega)) ++
      C.gates.map (shiftGate (2 * w) (by omega)) ++
      (majNands w C.output (by omega)).map QGate.rnand }

private theorem amp3_code {n : ℕ} (C : Program QGate n) :
    (amp3 C).code QGate.code =
      field (2 * n + 3 * C.ancillas + 6) ++
      field (3 * (n + C.ancillas) + 5) ++
      field (2 * n + 3 * C.gates.length + 6) ++
      (List.range n).flatMap (fun j => cnotCode j (n + C.ancillas)) ++
      (List.range n).flatMap (fun j => cnotCode j (2 * (n + C.ancillas))) ++
      C.gates.flatMap QGate.code ++
      C.gates.flatMap (shiftCode (n + C.ancillas)) ++
      C.gates.flatMap (shiftCode (2 * (n + C.ancillas))) ++
      majCode (n + C.ancillas) C.output.val := by
  have hlen : (amp3 C).gates.length = 2 * n + 3 * C.gates.length + 6 := by
    simp only [amp3, List.length_append, List.length_map, fanoutGatesAux_length, majNands_length]
    omega
  have hg0 : (C.gates.map (shiftGate (W := n + (2 * n + 3 * C.ancillas + 6)) 0 (by omega))).flatMap QGate.code =
      C.gates.flatMap QGate.code := by
    rw [flatMap_shiftGate_code, flatMap_shiftCode_zero]
  have hg1 : (C.gates.map (shiftGate (W := n + (2 * n + 3 * C.ancillas + 6)) (n + C.ancillas) (by omega))).flatMap QGate.code =
      C.gates.flatMap (shiftCode (n + C.ancillas)) :=
    flatMap_shiftGate_code _ _ _
  have hg2 : (C.gates.map (shiftGate (W := n + (2 * n + 3 * C.ancillas + 6)) (2 * (n + C.ancillas)) (by omega))).flatMap QGate.code =
      C.gates.flatMap (shiftCode (2 * (n + C.ancillas))) :=
    flatMap_shiftGate_code _ _ _
  unfold Program.code
  rw [hlen]
  simp only [amp3, List.flatMap_append, fanoutGatesAux_code, majNands_code, hg0, hg1, hg2,
    List.append_assoc]

private theorem amp3_polySize {F : ∀ n, Program QGate n} (hS : PolySize F) :
    PolySize (fun n => amp3 (F n)) := by
  obtain ⟨c, k, hck⟩ := hS
  refine ⟨5 * c + 12, k, fun n => ?_⟩
  have h1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
  have h2 := hck n
  have hlen : (amp3 (F n)).gates.length = 2 * n + 3 * (F n).gates.length + 6 := by
    simp only [amp3, List.length_append, List.length_map, fanoutGatesAux_length, majNands_length]
    omega
  change n + (2 * n + 3 * (F n).ancillas + 6) + (amp3 (F n)).gates.length ≤ _
  rw [hlen]
  nlinarith

private def majPoly (p : ℝ) : ℝ := 3 * p ^ 2 - 2 * p ^ 3

private theorem amp3_acceptance (F : ∀ n, Program QGate n) (x : Word) :
    acceptance (fun n => amp3 (F n)) x = majPoly (acceptance F x) := by
  let n := x.length
  let C := F n
  let w := n + C.ancillas
  let anc := 2 * n + 3 * C.ancillas + 6
  let W := n + anc
  have hW : W = 3 * w + 6 := by omega
  let x0 : Bits w := initial x C.ancillas
  let ψ : Amp w := runQ C.gates (ket x0)
  let b0 : Bits W := initial x anc
  have hb0_zero1 : ∀ j : Fin W, w ≤ j.val → j.val < w + n → b0 j = 0 := by
    intro j h1 _
    dsimp only [b0, initial]
    rw [dif_neg (by omega)]
  have hfan1 := runQ_fanoutGatesAux (W := W) w n (by omega) (by omega) b0 hb0_zero1
  let b1 : Bits W := fun j =>
    if h : w ≤ j.val ∧ j.val < w + n then b0 ⟨j.val - w, by omega⟩ else b0 j
  have hb1_zero2 : ∀ j : Fin W, 2 * w ≤ j.val → j.val < 2 * w + n → b1 j = 0 := by
    intro j h1 _
    dsimp only [b1]
    rw [dif_neg (by omega)]
    dsimp only [b0, initial]
    rw [dif_neg (by omega)]
  have hfan2 := runQ_fanoutGatesAux (W := W) (2 * w) n (by omega) (by omega) b1 hb1_zero2
  let b2 : Bits W := fun j =>
    if h : 2 * w ≤ j.val ∧ j.val < 2 * w + n then b1 ⟨j.val - 2 * w, by omega⟩ else b1 j
  have hb2_s0 : sliceBlock 0 (by omega) b2 = x0 := by
    funext i
    have hiw := i.isLt
    have hev : (embedFin (W := W) 0 (by omega) i).val = i.val := by dsimp [embedFin]; omega
    dsimp only [sliceBlock, b2]
    rw [dite_eq_right (fun h => by omega)]
    dsimp only [b1]
    rw [dite_eq_right (fun h => by omega)]
    dsimp only [b0, x0, initial]
    by_cases hi : i.val < x.length
    · rw [dite_eq_left (by omega), dite_eq_left hi]
      rw [word_getElem_congr x _ i.val (by omega) hi hev]
    · rw [dite_eq_right (fun h => by omega), dite_eq_right (fun h => hi h)]
  have hb2_s1 : sliceBlock w (by omega) b2 = x0 := by
    funext i
    have hiw := i.isLt
    have hev : (embedFin (W := W) w (by omega) i).val = w + i.val := rfl
    dsimp only [sliceBlock, b2]
    rw [dite_eq_right (fun h => by omega)]
    dsimp only [b1]
    by_cases hi : i.val < x.length
    · rw [dite_eq_left (by omega)]
      dsimp only [b0, x0, initial]
      rw [dite_eq_left (by omega), dite_eq_left hi]
      rw [word_getElem_congr x _ i.val (by omega) hi (by omega)]
    · rw [dite_eq_right (fun h => by omega)]
      dsimp only [b0, x0, initial]
      rw [dite_eq_right (fun h => by omega), dite_eq_right (fun h => hi h)]
  have hb2_s2 : sliceBlock (2 * w) (by omega) b2 = x0 := by
    funext i
    have hiw := i.isLt
    have hev : (embedFin (W := W) (2 * w) (by omega) i).val = 2 * w + i.val := rfl
    dsimp only [sliceBlock, b2]
    by_cases hi : i.val < x.length
    · rw [dite_eq_left (by omega)]
      dsimp only [b1]
      rw [dite_eq_right (fun h => by omega)]
      dsimp only [b0, x0, initial]
      rw [dite_eq_left (by omega), dite_eq_left hi]
      rw [word_getElem_congr x _ i.val (by omega) hi (by omega)]
    · rw [dite_eq_right (fun h => by omega)]
      dsimp only [b1]
      rw [dite_eq_right (fun h => by omega)]
      dsimp only [b0, x0, initial]
      rw [dite_eq_right (fun h => by omega), dite_eq_right (fun h => hi h)]
  have hb2_s3 : sliceBlock (w := 6) (3 * w) (by omega) b2 = 0 := by
    funext r
    have hrl := r.isLt
    have hev : (embedFin (W := W) (3 * w) (by omega) r).val = 3 * w + r.val := rfl
    dsimp only [sliceBlock, b2]
    rw [dite_eq_right (fun h => by omega)]
    dsimp only [b1]
    rw [dite_eq_right (fun h => by omega)]
    dsimp only [b0, initial]
    rw [dite_eq_right (fun h => by omega)]
    rfl
  have hket_b2 : ket b2 = fun y : Bits W =>
      ket x0 (sliceBlock 0 (by omega) y) *
      (ket x0 (sliceBlock w (by omega) y) *
       ket x0 (sliceBlock (2 * w) (by omega) y) *
       (if sliceBlock (w := 6) (3 * w) (by omega) y = 0 then (1 : ℂ) else 0)) := by
    funext y
    have hiff : y = b2 ↔
        sliceBlock 0 (by omega) y = x0 ∧
        sliceBlock w (by omega) y = x0 ∧
        sliceBlock (2 * w) (by omega) y = x0 ∧
        sliceBlock (w := 6) (3 * w) (by omega) y = 0 := by
      constructor
      · rintro rfl; exact ⟨hb2_s0, hb2_s1, hb2_s2, hb2_s3⟩
      · rintro ⟨h0, h1, h2, h3⟩
        apply (split3Equiv w W hW).injective
        change (sliceBlock 0 (by omega) y, sliceBlock w (by omega) y,
                sliceBlock (2 * w) (by omega) y, sliceBlock (w := 6) (3 * w) (by omega) y) =
               (sliceBlock 0 (by omega) b2, sliceBlock w (by omega) b2,
                sliceBlock (2 * w) (by omega) b2, sliceBlock (w := 6) (3 * w) (by omega) b2)
        rw [h0, h1, h2, h3, hb2_s0, hb2_s1, hb2_s2, hb2_s3]
    by_cases hy : y = b2
    · subst hy
      simp [ket, hb2_s0, hb2_s1, hb2_s2, hb2_s3]
    · simp only [ket, if_neg hy]
      by_cases h0 : sliceBlock 0 (by omega) y = x0
      · by_cases h1 : sliceBlock w (by omega) y = x0
        · by_cases h2 : sliceBlock (2 * w) (by omega) y = x0
          · have h3 : sliceBlock (w := 6) (3 * w) (by omega) y ≠ 0 :=
              fun h3 => hy (hiff.mpr ⟨h0, h1, h2, h3⟩)
            simp [h0, h1, h2, h3]
          · simp [h0, h1, h2]
        · simp [h0, h1]
      · simp [h0]
  have hblock0 :
      runQ (C.gates.map (shiftGate (W := W) 0 (by omega))) (ket b2) =
        fun y : Bits W =>
          ket x0 (sliceBlock w (by omega) y) *
          (ψ (sliceBlock 0 (by omega) y) *
           ket x0 (sliceBlock (2 * w) (by omega) y) *
           (if sliceBlock (w := 6) (3 * w) (by omega) y = 0 then (1 : ℂ) else 0)) := by
    rw [hket_b2, runQ_shift_factor]
    · funext y; ring
    · intro y z hyz
      have h1 : sliceBlock (w := w) w (by omega) y = sliceBlock (w := w) w (by omega) z :=
        funext fun i => hyz _ (Or.inr (by dsimp [embedFin]; omega))
      have h2 : sliceBlock (w := w) (2 * w) (by omega) y = sliceBlock (w := w) (2 * w) (by omega) z :=
        funext fun i => hyz _ (Or.inr (by dsimp [embedFin]; omega))
      have h3 : sliceBlock (w := 6) (3 * w) (by omega) y = sliceBlock (w := 6) (3 * w) (by omega) z :=
        funext fun i => hyz _ (Or.inr (by dsimp [embedFin]; omega))
      rw [h1, h2, h3]
  have hblock1 :
      runQ (C.gates.map (shiftGate (W := W) w (by omega)))
        (runQ (C.gates.map (shiftGate (W := W) 0 (by omega))) (ket b2)) =
        fun y : Bits W =>
          ket x0 (sliceBlock (2 * w) (by omega) y) *
          (ψ (sliceBlock 0 (by omega) y) *
           ψ (sliceBlock w (by omega) y) *
           (if sliceBlock (w := 6) (3 * w) (by omega) y = 0 then (1 : ℂ) else 0)) := by
    rw [hblock0, runQ_shift_factor]
    · funext y; ring
    · intro y z hyz
      have h0 : sliceBlock (w := w) 0 (by omega) y = sliceBlock (w := w) 0 (by omega) z :=
        funext fun i => hyz _ (Or.inl (by dsimp [embedFin]; omega))
      have h2 : sliceBlock (w := w) (2 * w) (by omega) y = sliceBlock (w := w) (2 * w) (by omega) z :=
        funext fun i => hyz _ (Or.inr (by dsimp [embedFin]; omega))
      have h3 : sliceBlock (w := 6) (3 * w) (by omega) y = sliceBlock (w := 6) (3 * w) (by omega) z :=
        funext fun i => hyz _ (Or.inr (by dsimp [embedFin]; omega))
      rw [h0, h2, h3]
  let Φ : Amp W := fun y =>
    ψ (sliceBlock 0 (by omega) y) *
    ψ (sliceBlock w (by omega) y) *
    ψ (sliceBlock (2 * w) (by omega) y) *
    (if sliceBlock (w := 6) (3 * w) (by omega) y = 0 then (1 : ℂ) else 0)
  have hblock2 :
      runQ (C.gates.map (shiftGate (W := W) (2 * w) (by omega)))
        (runQ (C.gates.map (shiftGate (W := W) w (by omega)))
          (runQ (C.gates.map (shiftGate (W := W) 0 (by omega))) (ket b2))) = Φ := by
    rw [hblock1, runQ_shift_factor]
    · funext y; dsimp only [Φ, ψ]; ring
    · intro y z hyz
      have h0 : sliceBlock (w := w) 0 (by omega) y = sliceBlock (w := w) 0 (by omega) z :=
        funext fun i => hyz _ (Or.inl (by dsimp [embedFin]; omega))
      have h1 : sliceBlock (w := w) w (by omega) y = sliceBlock (w := w) w (by omega) z :=
        funext fun i => hyz _ (Or.inl (by dsimp [embedFin]; omega))
      have h3 : sliceBlock (w := 6) (3 * w) (by omega) y = sliceBlock (w := 6) (3 * w) (by omega) z :=
        funext fun i => hyz _ (Or.inr (by dsimp [embedFin]; omega))
      rw [h0, h1, h3]
  have hrun_all :
      runQ (amp3 C).gates (ket b0) = runQ ((majNands (W := W) w C.output (by omega)).map QGate.rnand) Φ := by
    simp only [amp3, runQ_append]
    change runQ ((majNands (W := W) w C.output (by omega)).map QGate.rnand)
      (runQ (C.gates.map (shiftGate (W := W) (2 * w) (by omega)))
        (runQ (C.gates.map (shiftGate (W := W) w (by omega)))
          (runQ (C.gates.map (shiftGate (W := W) 0 (by omega)))
            (runQ (fanoutGatesAux (W := W) (2 * w) n (by omega) (by omega))
              (runQ (fanoutGatesAux (W := W) w n (by omega) (by omega)) (ket b0)))))) = _
    rw [hfan1]
    change runQ _ (runQ _ (runQ _ (runQ _ (runQ _ (ket b1))))) = _
    rw [hfan2]
    change runQ _ (runQ _ (runQ _ (runQ _ (ket b2)))) = _
    rw [hblock2]
  have hstep1 : acceptance (fun n => amp3 (F n)) x =
      probOne (⟨3 * w + 5, by omega⟩ : Fin W)
        (runQ ((majNands (W := W) w C.output (by omega)).map QGate.rnand) Φ) := by
    exact congrArg (probOne (⟨3 * w + 5, by omega⟩ : Fin W)) hrun_all
  rw [hstep1, runQ_rnands]
  change probOne (⟨3 * w + 5, by omega⟩ : Fin W) _ = majPoly (probOne C.output ψ)
  unfold probOne
  rw [← Equiv.sum_comp (nandsPerm (majNands (W := W) w C.output (by omega)))]
  have hsymm :
      (∑ z : Bits W,
        if (nandsPerm (majNands (W := W) w C.output (by omega)) z) ⟨3 * w + 5, by omega⟩ = 1
        then Complex.normSq (Φ ((nandsPerm (majNands (W := W) w C.output (by omega))).symm
          (nandsPerm (majNands (W := W) w C.output (by omega)) z)))
        else 0) =
      ∑ z : Bits W,
        if (nandsPerm (majNands (W := W) w C.output (by omega)) z) ⟨3 * w + 5, by omega⟩ = 1
        then Complex.normSq (Φ z)
        else 0 := by
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Equiv.symm_apply_apply]
  rw [hsymm, ← Equiv.sum_comp (split3Equiv w W hW).symm]
  simp_rw [Fintype.sum_prod_type]
  let ns (y : Bits w) : ℝ := Complex.normSq (ψ y)
  have hinner :
      (∑ y0 : Bits w, ∑ y1 : Bits w, ∑ y2 : Bits w, ∑ u : Bits 6,
        if (nandsPerm (majNands w C.output (by omega)) ((split3Equiv w W hW).symm (y0, y1, y2, u)))
            ⟨3 * w + 5, by omega⟩ = 1
        then Complex.normSq (Φ ((split3Equiv w W hW).symm (y0, y1, y2, u)))
        else 0) =
      ∑ y0 : Bits w, ∑ y1 : Bits w, ∑ y2 : Bits w,
        ((ind (y0 C.output) * ns y0) * (ind (y1 C.output) * ns y1) * ns y2 +
         (ind (y0 C.output) * ns y0) * ns y1 * (ind (y2 C.output) * ns y2) +
         ns y0 * (ind (y1 C.output) * ns y1) * (ind (y2 C.output) * ns y2) -
         (2 * (ind (y0 C.output) * ns y0)) * (ind (y1 C.output) * ns y1) * (ind (y2 C.output) * ns y2)) := by
    refine Finset.sum_congr rfl (fun y0 _ => Finset.sum_congr rfl (fun y1 _ =>
      Finset.sum_congr rfl (fun y2 _ => ?_)))
    rw [Finset.sum_eq_single (0 : Bits 6)]
    · let z := (split3Equiv w W hW).symm (y0, y1, y2, 0)
      have hs0 : sliceBlock 0 (by omega) z = y0 := split3_symm_slice0 hW y0 y1 y2 0
      have hs1 : sliceBlock w (by omega) z = y1 := split3_symm_slice1 hW y0 y1 y2 0
      have hs2 : sliceBlock (2 * w) (by omega) z = y2 := split3_symm_slice2 hW y0 y1 y2 0
      have hs3 : sliceBlock (w := 6) (3 * w) (by omega) z = 0 := split3_symm_slice3 hW y0 y1 y2 0
      have hz0 : ∀ r : Fin 6, z ⟨3 * w + r.val, by omega⟩ = 0 := fun r => congrFun hs3 r
      have hev := majNands_eval w C.output (by omega) z hz0
      have ha0 : z ⟨C.output.val, by omega⟩ = y0 C.output := by
        have hidx : (⟨C.output.val, by omega⟩ : Fin W) = embedFin 0 (by omega) C.output :=
          Fin.ext (by dsimp [embedFin]; omega)
        rw [hidx]
        exact congrFun hs0 C.output
      have ha1 : z ⟨w + C.output.val, by omega⟩ = y1 C.output := congrFun hs1 C.output
      have ha2 : z ⟨2 * w + C.output.val, by omega⟩ = y2 C.output := congrFun hs2 C.output
      rw [ha0, ha1, ha2] at hev
      have hphi : Complex.normSq (Φ z) = ns y0 * ns y1 * ns y2 := by
        dsimp only [Φ, ns]
        rw [hs0, hs1, hs2, hs3, if_pos rfl, mul_one, normSq_mul', normSq_mul']
      change (if (nandsPerm (majNands w C.output (by omega)) z) ⟨3 * w + 5, by omega⟩ = 1
        then Complex.normSq (Φ z) else 0) = _
      rw [hphi]
      have hite :
          (if (nandsPerm (majNands w C.output (by omega)) z) ⟨3 * w + 5, by omega⟩ = 1
           then ns y0 * ns y1 * ns y2 else 0) =
          (if (y0 C.output = 1 ∧ y1 C.output = 1) ∨
              (y0 C.output = 1 ∧ y2 C.output = 1) ∨
              (y1 C.output = 1 ∧ y2 C.output = 1) then (1 : ℝ) else 0) *
            (ns y0 * ns y1 * ns y2) := by
        by_cases hmaj : (y0 C.output = 1 ∧ y1 C.output = 1) ∨
            (y0 C.output = 1 ∧ y2 C.output = 1) ∨
            (y1 C.output = 1 ∧ y2 C.output = 1)
        · rw [if_pos (hev.mpr hmaj), if_pos hmaj, one_mul]
        · rw [if_neg (mt hev.mp hmaj), if_neg hmaj, zero_mul]
      rw [hite, ind_maj]
      ring
    · intro u _ hu
      have hs3 : sliceBlock (3 * w) (by omega) ((split3Equiv w W hW).symm (y0, y1, y2, u)) = u :=
        split3_symm_slice3 hW y0 y1 y2 u
      simp [Φ, hs3, hu, Complex.normSq_apply]
    · simp
  rw [hinner]
  have hp : (∑ y : Bits w, ind (y C.output) * ns y) =
      ∑ y : Bits w, if y C.output = 1 then Complex.normSq (ψ y) else 0 := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hy : y C.output = 1 <;> simp [ind, hy, ns]
  have h2p : (∑ y : Bits w, 2 * (ind (y C.output) * ns y)) =
      2 * ∑ y : Bits w, if y C.output = 1 then Complex.normSq (ψ y) else 0 := by
    rw [← Finset.mul_sum, hp]
  have hM : (∑ y : Bits w, ns y) = 1 := by
    change ∑ y : Bits w, Complex.normSq (runQ C.gates (ket x0) y) = 1
    rw [runQ_mass]
    classical
    simp [ket, apply_ite Complex.normSq]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [triple_sum_factor, triple_sum_factor, triple_sum_factor, triple_sum_factor]
  rw [h2p, hp, hM]
  unfold majPoly
  ring

private theorem majPoly_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    majPoly p ≤ majPoly q := by
  have hdiff : majPoly q - majPoly p =
      (q - p) * (2 * p * (1 - p) + 2 * q * (1 - q) + p * (1 - q) + q * (1 - p)) := by
    unfold majPoly; ring
  have h1 : 0 ≤ q - p := by linarith
  have h2 : 0 ≤ 2 * p * (1 - p) + 2 * q * (1 - q) + p * (1 - q) + q * (1 - p) := by
    have hp1 : 0 ≤ 1 - p := by linarith
    have hq1 : 0 ≤ 1 - q := by linarith
    have hq0 : 0 ≤ q := by linarith
    nlinarith
  have hmul : 0 ≤ majPoly q - majPoly p := by
    rw [hdiff]
    exact mul_nonneg h1 h2
  linarith

private theorem amp3_uniform {F : ∀ n, Program QGate n} (hF : Uniform F QGate.code) :
    Uniform (fun n => amp3 (F n)) QGate.code := by
  let k (n : ℕ) : ℕ := (F n).ancillas
  let o (n : ℕ) : ℕ := (F n).output.val
  let m (n : ℕ) : ℕ := (F n).gates.length
  let G (n : ℕ) : Word := (F n).gates.flatMap QGate.code
  let X (n : ℕ) : Word := Lang.enc [n, k n, o n, m n] (G n)
  have hX_eq (n : ℕ) : field n ++ (F n).code QGate.code = X n := by
    simp only [X, k, o, m, G, Program.code, Lang.enc, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
  have h_in : BindTM.PC (fun n => List.replicate n true) X := by
    have hn : BindTM.PC (fun n => List.replicate n true) (fun n => field n) := by
      simpa only [field, List.nil_append] using
        CG.clean_wrap (fun n => List.replicate n true) [] [false]
    simpa only [hX_eq] using concatPC hn (PairSim.clean hF)
  have h_hdr : BindTM.PC X (fun n => Lang.enc [n, k n, o n, m n] []) :=
    dropTail4 (fun n => n) k o m G
  let eW : Lang.Env → ℕ := fun v => Lang.read 0 v + Lang.read 1 v
  have hW : Lang.Num eW := (Lang.Num.var 0).add (Lang.Num.var 1)
  let e2W : Lang.Env → ℕ := fun v => 2 * eW v
  have h2W : Lang.Num e2W := (Lang.Num.const 2).mul hW
  let e3W : Lang.Env → ℕ := fun v => 3 * eW v
  have h3W : Lang.Num e3W := (Lang.Num.const 3).mul hW
  have p_head : BindTM.PC X (fun n =>
      field (2 * n + 3 * k n + 6) ++
      field (3 * (n + k n) + 5) ++
      field (2 * n + 3 * m n + 6)) := by
    let fAnc : Lang.Env → ℕ := fun v => (2 * Lang.read 0 v + 3 * Lang.read 1 v) + 6
    let fOut : Lang.Env → ℕ := fun v => 3 * eW v + 5
    let fCnt : Lang.Env → ℕ := fun v => (2 * Lang.read 0 v + 3 * Lang.read 3 v) + 6
    have hfAnc : Lang.Num fAnc :=
      (((Lang.Num.const 2).mul (.var 0)).add ((Lang.Num.const 3).mul (.var 1))).add (.const 6)
    have hfOut : Lang.Num fOut := h3W.add (.const 5)
    have hfCnt : Lang.Num fCnt :=
      (((Lang.Num.const 2).mul (.var 0)).add ((Lang.Num.const 3).mul (.var 3))).add (.const 6)
    have hr := Gap.regs 4 (fun n => [n, k n, o n, m n]) (fun _ => rfl) (fun _ => [])
      [fAnc, fOut, fCnt]
      (by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]
        exact ⟨hfAnc, hfOut, hfCnt⟩)
    have hEq (n : ℕ) :
        Lang.enc ([fAnc, fOut, fCnt].map (fun f => f [n, k n, o n, m n])) [] =
          field (2 * n + 3 * k n + 6) ++ field (3 * (n + k n) + 5) ++ field (2 * n + 3 * m n + 6) := by
      simp only [Lang.enc, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
      rfl
    exact BindTM.seqC h_hdr (by simpa only [hEq] using hr)
  have p_fan1 : BindTM.PC X (fun n => (List.range n).flatMap (fun j => cnotCode j (n + k n))) := by
    have hr := Gap.regs 4 (fun n => [n, k n, o n, m n]) (fun _ => rfl) (fun _ => [])
      [Lang.read 0, eW]
      (by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]
        exact ⟨Lang.Num.var 0, hW⟩)
    have hEq (n : ℕ) :
        Lang.enc ([Lang.read 0, eW].map (fun f => f [n, k n, o n, m n])) [] =
          field n ++ field (n + k n) := by
      simp only [Lang.enc, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
      rfl
    exact BindTM.seqC h_hdr (BindTM.seqC (by simpa only [hEq] using hr)
      (fanoutPC (fun n => n) (fun n => n + k n)))
  have p_fan2 : BindTM.PC X (fun n => (List.range n).flatMap (fun j => cnotCode j (2 * (n + k n)))) := by
    have hr := Gap.regs 4 (fun n => [n, k n, o n, m n]) (fun _ => rfl) (fun _ => [])
      [Lang.read 0, e2W]
      (by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]
        exact ⟨Lang.Num.var 0, h2W⟩)
    have hEq (n : ℕ) :
        Lang.enc ([Lang.read 0, e2W].map (fun f => f [n, k n, o n, m n])) [] =
          field n ++ field (2 * (n + k n)) := by
      simp only [Lang.enc, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
      rfl
    exact BindTM.seqC h_hdr (BindTM.seqC (by simpa only [hEq] using hr)
      (fanoutPC (fun n => n) (fun n => 2 * (n + k n))))
  have p_c0 : BindTM.PC X G :=
    Gap.wipe_regs 4 (fun n => [n, k n, o n, m n]) (fun _ => rfl) G
  have p_c1 : BindTM.PC X (fun n => (F n).gates.flatMap (shiftCode (n + k n))) := by
    have hr := Gap.regs 4 (fun n => [n, k n, o n, m n]) (fun _ => rfl) G
      [Lang.read 3, eW]
      (by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]
        exact ⟨Lang.Num.var 3, hW⟩)
    have hEq (n : ℕ) :
        Lang.enc ([Lang.read 3, eW].map (fun f => f [n, k n, o n, m n])) (G n) =
          field (F n).gates.length ++ field (n + k n) ++ (F n).gates.flatMap QGate.code := by
      simp only [Lang.enc, m, G, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
      rfl
    exact BindTM.seqC (by simpa only [hEq] using hr)
      (shiftGatesPC (fun n => n + (F n).ancillas) (fun n => n + k n) (fun n => (F n).gates))
  have p_c2 : BindTM.PC X (fun n => (F n).gates.flatMap (shiftCode (2 * (n + k n)))) := by
    have hr := Gap.regs 4 (fun n => [n, k n, o n, m n]) (fun _ => rfl) G
      [Lang.read 3, e2W]
      (by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]
        exact ⟨Lang.Num.var 3, h2W⟩)
    have hEq (n : ℕ) :
        Lang.enc ([Lang.read 3, e2W].map (fun f => f [n, k n, o n, m n])) (G n) =
          field (F n).gates.length ++ field (2 * (n + k n)) ++ (F n).gates.flatMap QGate.code := by
      simp only [Lang.enc, m, G, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
      rfl
    exact BindTM.seqC (by simpa only [hEq] using hr)
      (shiftGatesPC (fun n => n + (F n).ancillas) (fun n => 2 * (n + k n)) (fun n => (F n).gates))
  have p_maj : BindTM.PC X (fun n => majCode (n + k n) (o n)) := by
    let fs : List (Lang.Env → ℕ) :=
      [ fun _ => 0, Lang.read 2, fun v => eW v + Lang.read 2 v, e3W,
        fun _ => 0, Lang.read 2, fun v => e2W v + Lang.read 2 v, fun v => e3W v + 1,
        fun _ => 0, fun v => eW v + Lang.read 2 v, fun v => e2W v + Lang.read 2 v, fun v => e3W v + 2,
        fun _ => 0, e3W, fun v => e3W v + 1, fun v => e3W v + 3,
        fun _ => 0, fun v => e3W v + 3, fun v => e3W v + 3, fun v => e3W v + 4,
        fun _ => 0, fun v => e3W v + 4, fun v => e3W v + 2, fun v => e3W v + 5 ]
    have hfs : ∀ f ∈ fs, Lang.Num f := by
      simp only [fs, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨.const 0, .var 2, hW.add (.var 2), h3W,
             .const 0, .var 2, h2W.add (.var 2), h3W.add (.const 1),
             .const 0, hW.add (.var 2), h2W.add (.var 2), h3W.add (.const 2),
             .const 0, h3W, h3W.add (.const 1), h3W.add (.const 3),
             .const 0, h3W.add (.const 3), h3W.add (.const 3), h3W.add (.const 4),
             .const 0, h3W.add (.const 4), h3W.add (.const 2), h3W.add (.const 5)⟩
    have hr := Gap.regs 4 (fun n => [n, k n, o n, m n]) (fun _ => rfl) (fun _ => []) fs hfs
    have hEq (n : ℕ) :
        Lang.enc (fs.map (fun f => f [n, k n, o n, m n])) [] = majCode (n + k n) (o n) := by
      simp only [Lang.enc, List.append_nil]
      rfl
    exact BindTM.seqC h_hdr (by simpa only [hEq] using hr)
  have hall :=
    concatPC p_head (concatPC p_fan1 (concatPC p_fan2 (concatPC p_c0 (concatPC p_c1 (concatPC p_c2 p_maj)))))
  have hcode (n : ℕ) :
      (field (2 * n + 3 * k n + 6) ++ field (3 * (n + k n) + 5) ++ field (2 * n + 3 * m n + 6)) ++
        ((List.range n).flatMap (fun j => cnotCode j (n + k n)) ++
        ((List.range n).flatMap (fun j => cnotCode j (2 * (n + k n))) ++
        (G n ++
        ((F n).gates.flatMap (shiftCode (n + k n)) ++
        ((F n).gates.flatMap (shiftCode (2 * (n + k n))) ++
        majCode (n + k n) (o n)))))) = (amp3 (F n)).code QGate.code := by
    rw [amp3_code]
    simp only [k, o, m, G, List.append_assoc]
  have hall' : BindTM.PC X (fun n => (amp3 (F n)).code QGate.code) := by
    rwa [show (fun n =>
      (field (2 * n + 3 * k n + 6) ++ field (3 * (n + k n) + 5) ++ field (2 * n + 3 * m n + 6)) ++
        ((List.range n).flatMap (fun j => cnotCode j (n + k n)) ++
        ((List.range n).flatMap (fun j => cnotCode j (2 * (n + k n))) ++
        (G n ++
        ((F n).gates.flatMap (shiftCode (n + k n)) ++
        ((F n).gates.flatMap (shiftCode (2 * (n + k n))) ++
        majCode (n + k n) (o n))))))) =
      (fun n => (amp3 (F n)).code QGate.code) from funext hcode] at hall
  exact pc_to_poly (BindTM.seqC h_in hall')

private theorem main :
    ∀ L : DecisionLanguage, L ∈ BQP →
      ∃ F : ∀ n, Program QGate n,
        Uniform F QGate.code ∧ PolySize F ∧
        ∀ x, (x ∈ L → (20 : ℝ) / 27 ≤ acceptance F x) ∧
             (x ∉ L → acceptance F x ≤ (7 : ℝ) / 27) := by
  rintro L ⟨F, hU, hS, hA⟩
  refine ⟨fun n => amp3 (F n), amp3_uniform hU, amp3_polySize hS, fun x => ?_⟩
  rw [amp3_acceptance]
  obtain ⟨hF0, hF1⟩ := acceptance_mem_unitInterval F x
  have hx := hA x
  constructor
  · intro hmem
    calc (20 : ℝ) / 27 = majPoly ((2 : ℝ) / 3) := by norm_num [majPoly]
      _ ≤ majPoly (acceptance F x) := majPoly_mono (by norm_num) (hx.1 hmem) hF1
  · intro hnot
    calc majPoly (acceptance F x) ≤ majPoly ((1 : ℝ) / 3) :=
          majPoly_mono hF0 (hx.2 hnot) (by norm_num)
      _ = (7 : ℝ) / 27 := by norm_num [majPoly]

end QuantumAmp

namespace UniformUtilExtra

open PEqualBQP
open PEqualBQP.UniformLanguages
open PairMod

private theorem dropTail3 {ι : Type} (r0 r1 r2 : ι → ℕ) (w : ι → Word) :
    BindTM.PC
      (fun i => Lang.enc [r0 i, r1 i, r2 i] (w i))
      (fun i => Lang.enc [r0 i, r1 i, r2 i] []) := by
  let u (i : ι) : Word := Lang.enc [r0 i, r1 i, r2 i] (w i)
  let sum3 : Lang.Env → ℕ := fun v =>
    ((Lang.read 1 v + 1) + (Lang.read 2 v + 1)) + (Lang.read 3 v + 1)
  let rem3 : Lang.Env → ℕ := fun v => Lang.read 0 v - sum3 v
  have hsum3 : Lang.Num sum3 :=
    (((Lang.Num.var 1).add (.const 1)).add ((Lang.Num.var 2).add (.const 1))).add
      ((Lang.Num.var 3).add (.const 1))
  have hrem3 : Lang.Num rem3 := (Lang.Num.var 0).sub hsum3
  have h1 : BindTM.PC u (fun i => Lang.enc [(u i).length, r0 i, r1 i, r2 i] (w i)) := by
    simpa only [u, Lang.enc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc] using Gap.Head.mark u
  have h2 := Gap.regs 4
    (fun i => [(u i).length, r0 i, r1 i, r2 i]) (fun _ => rfl) w
    [rem3, Lang.read 1, Lang.read 2, Lang.read 3]
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨hrem3, Lang.Num.var 1, Lang.Num.var 2, Lang.Num.var 3⟩)
  have hrem_eq (i : ι) : rem3 [(u i).length, r0 i, r1 i, r2 i] = (w i).length := by
    change (Lang.enc [r0 i, r1 i, r2 i] (w i)).length -
      (((r0 i + 1) + (r1 i + 1)) + (r2 i + 1)) = (w i).length
    simp only [Lang.enc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, Lang.markLen]
    omega
  have h2' : BindTM.PC
      (fun i => Lang.enc [(u i).length, r0 i, r1 i, r2 i] (w i))
      (fun i => field (w i).length ++ ([r0 i, r1 i, r2 i].flatMap field ++ (w i ++ []))) := by
    have e1 (i : ι) : Lang.read 1 [(u i).length, r0 i, r1 i, r2 i] = r0 i := rfl
    have e2 (i : ι) : Lang.read 2 [(u i).length, r0 i, r1 i, r2 i] = r1 i := rfl
    have e3 (i : ι) : Lang.read 3 [(u i).length, r0 i, r1 i, r2 i] = r2 i := rfl
    simpa only [List.map_cons, List.map_nil, hrem_eq, e1, e2, e3,
      Lang.enc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc] using h2
  have h3 := Gap.walk 3 (fun i => [r0 i, r1 i, r2 i]) (fun _ => rfl)
    w (fun _ => []) (fun _ => [])
  have hnil (x : Word) : x.flatMap (fun _ => ([] : Word)) = [] := by
    induction x with
    | nil => rfl
    | cons a l ih => simp [ih]
  have h3' : BindTM.PC
      (fun i => field (w i).length ++ ([r0 i, r1 i, r2 i].flatMap field ++ (w i ++ [])))
      (fun i => Lang.enc [r0 i, r1 i, r2 i] []) := by
    simpa only [hnil, List.append_nil, Lang.enc] using h3
  exact BindTM.seqC h1 (BindTM.seqC h2' h3')

end UniformUtilExtra

namespace QuantumAnd

open PEqualBQP
open PEqualBQP.UniformLanguages
open PairMod
open UniformUtil
open UniformUtilExtra
open QuantumAmp

private def andNands {W : ℕ} (w₁ w₂ : ℕ) (o₁ : Fin w₁) (o₂ : Fin w₂) (hW : w₁ + w₂ + 2 ≤ W) :
    List (Nand W) :=
  let a0 : Fin W := ⟨o₁.val, by omega⟩
  let a1 : Fin W := ⟨w₁ + o₂.val, by omega⟩
  let u0 : Fin W := ⟨w₁ + w₂, by omega⟩
  let u1 : Fin W := ⟨w₁ + w₂ + 1, by omega⟩
  [ ⟨a0, a1, u0, fun h => by have := congrArg Fin.val h; dsimp only [a0, u0] at this; omega,
                 fun h => by have := congrArg Fin.val h; dsimp only [a1, u0] at this; omega⟩,
    ⟨u0, u0, u1, fun h => by have := congrArg Fin.val h; dsimp only [u0, u1] at this; omega,
                 fun h => by have := congrArg Fin.val h; dsimp only [u0, u1] at this; omega⟩ ]

private def andCode (w₁ w₂ o₁ o₂ : ℕ) : Word :=
  [0, o₁, w₁ + o₂, w₁ + w₂,
   0, w₁ + w₂, w₁ + w₂, w₁ + w₂ + 1].flatMap field

private theorem andNands_length {W : ℕ} (w₁ w₂ : ℕ) (o₁ : Fin w₁) (o₂ : Fin w₂)
    (hW : w₁ + w₂ + 2 ≤ W) :
    (andNands w₁ w₂ o₁ o₂ hW).length = 2 := rfl

private theorem andNands_code {W : ℕ} (w₁ w₂ : ℕ) (o₁ : Fin w₁) (o₂ : Fin w₂)
    (hW : w₁ + w₂ + 2 ≤ W) :
    ((andNands w₁ w₂ o₁ o₂ hW).map QGate.rnand).flatMap QGate.code =
      andCode w₁ w₂ o₁.val o₂.val := by
  simp [andNands, andCode, QGate.code, Nand.code, List.append_assoc]

private theorem and_nand_eval (b0 b1 : Fin 2) :
    let t0 := 1 - b0 * b1
    (1 - t0 * t0 = 1) ↔ (b0 = 1 ∧ b1 = 1) := by
  revert b0 b1; decide

private theorem andNands_eval {W : ℕ} (w₁ w₂ : ℕ) (o₁ : Fin w₁) (o₂ : Fin w₂)
    (hW : w₁ + w₂ + 2 ≤ W) (z : Bits W)
    (hz : ∀ r : Fin 2, z ⟨w₁ + w₂ + r.val, by omega⟩ = 0) :
    (nandsPerm (andNands w₁ w₂ o₁ o₂ hW) z) ⟨w₁ + w₂ + 1, by omega⟩ = 1 ↔
      (z ⟨o₁.val, by omega⟩ = 1 ∧ z ⟨w₁ + o₂.val, by omega⟩ = 1) := by
  let a0 : Fin W := ⟨o₁.val, by omega⟩
  let a1 : Fin W := ⟨w₁ + o₂.val, by omega⟩
  let u0 : Fin W := ⟨w₁ + w₂, by omega⟩
  let u1 : Fin W := ⟨w₁ + w₂ + 1, by omega⟩
  let g0 : Nand W := ⟨a0, a1, u0,
    fun h => by have := congrArg Fin.val h; dsimp only [a0, u0] at this; omega,
    fun h => by have := congrArg Fin.val h; dsimp only [a1, u0] at this; omega⟩
  let g1 : Nand W := ⟨u0, u0, u1,
    fun h => by have := congrArg Fin.val h; dsimp only [u0, u1] at this; omega,
    fun h => by have := congrArg Fin.val h; dsimp only [u0, u1] at this; omega⟩
  have hperm : nandsPerm (andNands w₁ w₂ o₁ o₂ hW) z = g1.toggle (g0.toggle z) := rfl
  rw [hperm]
  have hu0 : z u0 = 0 := hz ⟨0, by omega⟩
  have hu1 : z u1 = 0 := hz ⟨1, by omega⟩
  let z1 := g0.toggle z
  let z2 := g1.toggle z1
  have h1_u0 : z1 u0 = 1 - z a0 * z a1 := by
    have h := toggle_at_dst g0 z
    change z1 u0 = z u0 + (1 - z a0 * z a1) at h
    rw [h, hu0, zero_add]
  have h1_u1 : z1 u1 = 0 := (toggle_at_ne g0 z (by dsimp [u1, g0, u0]; omega)).trans hu1
  have h2_u1 : z2 u1 = 1 - z1 u0 * z1 u0 := by
    have h := toggle_at_dst g1 z1
    change z2 u1 = z1 u1 + (1 - z1 u0 * z1 u0) at h
    rw [h, h1_u1, zero_add]
  change z2 u1 = 1 ↔ _
  rw [h2_u1, h1_u0]
  exact and_nand_eval (z a0) (z a1)

private def split2Equiv (w₁ w₂ W : ℕ) (hW : W = w₁ + w₂ + 2) :
    Bits W ≃ Bits w₁ × Bits w₂ × Bits 2 where
  toFun z :=
    (sliceBlock 0 (by omega) z,
     sliceBlock w₁ (by omega) z,
     sliceBlock (w₁ + w₂) (by omega) z)
  invFun p j :=
    if h0 : j.val < w₁ then p.1 ⟨j.val, h0⟩
    else if h1 : j.val < w₁ + w₂ then p.2.1 ⟨j.val - w₁, by omega⟩
    else p.2.2 ⟨j.val - (w₁ + w₂), by omega⟩
  left_inv z := by
    funext j
    by_cases h0 : j.val < w₁
    · dsimp only
      rw [dif_pos h0]
      exact congrArg z (Fin.ext (by dsimp [embedFin]; omega))
    · by_cases h1 : j.val < w₁ + w₂
      · dsimp only
        rw [dif_neg h0, dif_pos h1]
        exact congrArg z (Fin.ext (by dsimp [embedFin]; omega))
      · dsimp only
        rw [dif_neg h0, dif_neg h1]
        exact congrArg z (Fin.ext (by dsimp [embedFin]; omega))
  right_inv p := by
    rcases p with ⟨y1, y2, u⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      dsimp only [sliceBlock]
      rw [dif_pos (by dsimp [embedFin]; omega)]
      exact congrArg y1 (Fin.ext (by dsimp [embedFin]; omega))
    · funext i
      dsimp only [sliceBlock]
      rw [dif_neg (by dsimp [embedFin]; omega), dif_pos (by dsimp [embedFin]; omega)]
      exact congrArg y2 (Fin.ext (by dsimp [embedFin]; omega))
    · funext i
      dsimp only [sliceBlock]
      rw [dif_neg (by dsimp [embedFin]; omega), dif_neg (by dsimp [embedFin]; omega)]
      exact congrArg u (Fin.ext (by dsimp [embedFin]; omega))

private theorem split2_symm_slice0 {w₁ w₂ W : ℕ} (hW : W = w₁ + w₂ + 2)
    (y1 : Bits w₁) (y2 : Bits w₂) (u : Bits 2) :
    sliceBlock 0 (by omega) ((split2Equiv w₁ w₂ W hW).symm (y1, y2, u)) = y1 :=
  congrArg Prod.fst ((split2Equiv w₁ w₂ W hW).apply_symm_apply (y1, y2, u))

private theorem split2_symm_slice1 {w₁ w₂ W : ℕ} (hW : W = w₁ + w₂ + 2)
    (y1 : Bits w₁) (y2 : Bits w₂) (u : Bits 2) :
    sliceBlock w₁ (by omega) ((split2Equiv w₁ w₂ W hW).symm (y1, y2, u)) = y2 :=
  congrArg (fun p => p.2.1) ((split2Equiv w₁ w₂ W hW).apply_symm_apply (y1, y2, u))

private theorem split2_symm_slice2 {w₁ w₂ W : ℕ} (hW : W = w₁ + w₂ + 2)
    (y1 : Bits w₁) (y2 : Bits w₂) (u : Bits 2) :
    sliceBlock (w₁ + w₂) (by omega) ((split2Equiv w₁ w₂ W hW).symm (y1, y2, u)) = u :=
  congrArg (fun p => p.2.2) ((split2Equiv w₁ w₂ W hW).apply_symm_apply (y1, y2, u))

private theorem ind_and (a b : Fin 2) :
    (if a = 1 ∧ b = 1 then (1 : ℝ) else 0) = ind a * ind b := by
  fin_cases a <;> fin_cases b <;> simp [ind]

private def andCircuit {n : ℕ} (C₁ C₂ : Program QGate n) : Program QGate n :=
  let w₁ := n + C₁.ancillas
  let w₂ := n + C₂.ancillas
  let anc := n + C₁.ancillas + C₂.ancillas + 2
  { ancillas := anc
    output := ⟨w₁ + w₂ + 1, by omega⟩
    gates :=
      fanoutGatesAux w₁ n (by omega) (by omega) ++
      C₁.gates.map (shiftGate 0 (by omega)) ++
      C₂.gates.map (shiftGate w₁ (by omega)) ++
      (andNands w₁ w₂ C₁.output C₂.output (by omega)).map QGate.rnand }

private theorem andCircuit_code {n : ℕ} (C₁ C₂ : Program QGate n) :
    (andCircuit C₁ C₂).code QGate.code =
      field (n + C₁.ancillas + C₂.ancillas + 2) ++
      field ((n + C₁.ancillas) + (n + C₂.ancillas) + 1) ++
      field (n + C₁.gates.length + C₂.gates.length + 2) ++
      (List.range n).flatMap (fun j => cnotCode j (n + C₁.ancillas)) ++
      C₁.gates.flatMap QGate.code ++
      C₂.gates.flatMap (shiftCode (n + C₁.ancillas)) ++
      andCode (n + C₁.ancillas) (n + C₂.ancillas) C₁.output.val C₂.output.val := by
  have hlen : (andCircuit C₁ C₂).gates.length = n + C₁.gates.length + C₂.gates.length + 2 := by
    simp only [andCircuit, List.length_append, List.length_map, fanoutGatesAux_length,
      andNands_length]
  have hg1 : (C₁.gates.map (shiftGate (W := n + (n + C₁.ancillas + C₂.ancillas + 2)) 0 (by omega))).flatMap QGate.code =
      C₁.gates.flatMap QGate.code := by
    rw [flatMap_shiftGate_code, flatMap_shiftCode_zero]
  have hg2 : (C₂.gates.map (shiftGate (W := n + (n + C₁.ancillas + C₂.ancillas + 2)) (n + C₁.ancillas) (by omega))).flatMap QGate.code =
      C₂.gates.flatMap (shiftCode (n + C₁.ancillas)) :=
    flatMap_shiftGate_code _ _ _
  unfold Program.code
  rw [hlen]
  simp only [andCircuit, List.flatMap_append, fanoutGatesAux_code, andNands_code, hg1, hg2,
    List.append_assoc]

private theorem andCircuit_polySize {F₁ F₂ : ∀ n, Program QGate n}
    (hS₁ : PolySize F₁) (hS₂ : PolySize F₂) :
    PolySize (fun n => andCircuit (F₁ n) (F₂ n)) := by
  obtain ⟨c₁, k₁, hck₁⟩ := hS₁
  obtain ⟨c₂, k₂, hck₂⟩ := hS₂
  refine ⟨2 * c₁ + c₂ + 4, max k₁ k₂, fun n => ?_⟩
  have h1 := hck₁ n
  have h2 := hck₂ n
  have hp0 : 1 ≤ (n + 1) ^ max k₁ k₂ := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hp1 : (n + 1) ^ k₁ ≤ (n + 1) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  have hp2 : (n + 1) ^ k₂ ≤ (n + 1) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
  have h1' : n + (F₁ n).ancillas + (F₁ n).gates.length ≤ c₁ * (n + 1) ^ max k₁ k₂ :=
    le_trans h1 (Nat.mul_le_mul_left c₁ hp1)
  have h2' : n + (F₂ n).ancillas + (F₂ n).gates.length ≤ c₂ * (n + 1) ^ max k₁ k₂ :=
    le_trans h2 (Nat.mul_le_mul_left c₂ hp2)
  have hlen : (andCircuit (F₁ n) (F₂ n)).gates.length =
      n + (F₁ n).gates.length + (F₂ n).gates.length + 2 := by
    simp only [andCircuit, List.length_append, List.length_map, fanoutGatesAux_length,
      andNands_length]
  change n + (n + (F₁ n).ancillas + (F₂ n).ancillas + 2) +
      (andCircuit (F₁ n) (F₂ n)).gates.length ≤ _
  rw [hlen]
  nlinarith

private theorem andCircuit_acceptance (F₁ F₂ : ∀ n, Program QGate n) (x : Word) :
    acceptance (fun n => andCircuit (F₁ n) (F₂ n)) x = acceptance F₁ x * acceptance F₂ x := by
  let n := x.length
  let C₁ := F₁ n
  let C₂ := F₂ n
  let w₁ := n + C₁.ancillas
  let w₂ := n + C₂.ancillas
  let anc := n + C₁.ancillas + C₂.ancillas + 2
  let W := n + anc
  have hW : W = w₁ + w₂ + 2 := by omega
  let x1 : Bits w₁ := initial x C₁.ancillas
  let x2 : Bits w₂ := initial x C₂.ancillas
  let ψ₁ : Amp w₁ := runQ C₁.gates (ket x1)
  let ψ₂ : Amp w₂ := runQ C₂.gates (ket x2)
  let b0 : Bits W := initial x anc
  have hb0_zero : ∀ j : Fin W, w₁ ≤ j.val → j.val < w₁ + n → b0 j = 0 := by
    intro j h1 _
    dsimp only [b0, initial]
    rw [dif_neg (by omega)]
  have hfan := runQ_fanoutGatesAux (W := W) w₁ n (by omega) (by omega) b0 hb0_zero
  let b1 : Bits W := fun j =>
    if h : w₁ ≤ j.val ∧ j.val < w₁ + n then b0 ⟨j.val - w₁, by omega⟩ else b0 j
  have hb1_s0 : sliceBlock 0 (by omega) b1 = x1 := by
    funext i
    have hiw := i.isLt
    have hev : (embedFin (W := W) 0 (by omega) i).val = i.val := by dsimp [embedFin]; omega
    dsimp only [sliceBlock, b1]
    rw [dite_eq_right (fun h => by omega)]
    dsimp only [b0, x1, initial]
    by_cases hi : i.val < x.length
    · rw [dite_eq_left (by omega), dite_eq_left hi]
      rw [word_getElem_congr x _ i.val (by omega) hi hev]
    · rw [dite_eq_right (fun h => by omega), dite_eq_right (fun h => hi h)]
  have hb1_s1 : sliceBlock w₁ (by omega) b1 = x2 := by
    funext i
    have hiw := i.isLt
    have hev : (embedFin (W := W) w₁ (by omega) i).val = w₁ + i.val := rfl
    dsimp only [sliceBlock, b1]
    by_cases hi : i.val < x.length
    · rw [dite_eq_left (by omega)]
      dsimp only [b0, x2, initial]
      rw [dite_eq_left (by omega), dite_eq_left hi]
      rw [word_getElem_congr x _ i.val (by omega) hi (by omega)]
    · rw [dite_eq_right (fun h => by omega)]
      dsimp only [b0, x2, initial]
      rw [dite_eq_right (fun h => by omega), dite_eq_right (fun h => hi h)]
  have hb1_s2 : sliceBlock (w := 2) (w₁ + w₂) (by omega) b1 = 0 := by
    funext r
    have hrl := r.isLt
    have hev : (embedFin (W := W) (w₁ + w₂) (by omega) r).val = w₁ + w₂ + r.val := rfl
    dsimp only [sliceBlock, b1]
    rw [dite_eq_right (fun h => by omega)]
    dsimp only [b0, initial]
    rw [dite_eq_right (fun h => by omega)]
    rfl
  have hket_b1 : ket b1 = fun y : Bits W =>
      ket x1 (sliceBlock 0 (by omega) y) *
      (ket x2 (sliceBlock w₁ (by omega) y) *
       (if sliceBlock (w := 2) (w₁ + w₂) (by omega) y = 0 then (1 : ℂ) else 0)) := by
    funext y
    have hiff : y = b1 ↔
        sliceBlock 0 (by omega) y = x1 ∧
        sliceBlock w₁ (by omega) y = x2 ∧
        sliceBlock (w := 2) (w₁ + w₂) (by omega) y = 0 := by
      constructor
      · rintro rfl; exact ⟨hb1_s0, hb1_s1, hb1_s2⟩
      · rintro ⟨h0, h1, h2⟩
        apply (split2Equiv w₁ w₂ W hW).injective
        change (sliceBlock 0 (by omega) y, sliceBlock w₁ (by omega) y,
                sliceBlock (w := 2) (w₁ + w₂) (by omega) y) =
               (sliceBlock 0 (by omega) b1, sliceBlock w₁ (by omega) b1,
                sliceBlock (w := 2) (w₁ + w₂) (by omega) b1)
        rw [h0, h1, h2, hb1_s0, hb1_s1, hb1_s2]
    by_cases hy : y = b1
    · subst hy
      simp [ket, hb1_s0, hb1_s1, hb1_s2]
    · simp only [ket, if_neg hy]
      by_cases h0 : sliceBlock 0 (by omega) y = x1
      · by_cases h1 : sliceBlock w₁ (by omega) y = x2
        · have h2 : sliceBlock (w := 2) (w₁ + w₂) (by omega) y ≠ 0 :=
            fun h2 => hy (hiff.mpr ⟨h0, h1, h2⟩)
          simp [h0, h1, h2]
        · simp [h0, h1]
      · simp [h0]
  have hblock1 :
      runQ (C₁.gates.map (shiftGate (W := W) 0 (by omega))) (ket b1) =
        fun y : Bits W =>
          ket x2 (sliceBlock w₁ (by omega) y) *
          (ψ₁ (sliceBlock 0 (by omega) y) *
           (if sliceBlock (w := 2) (w₁ + w₂) (by omega) y = 0 then (1 : ℂ) else 0)) := by
    rw [hket_b1, runQ_shift_factor]
    · funext y; ring
    · intro y z hyz
      have h1 : sliceBlock (w := w₂) w₁ (by omega) y = sliceBlock (w := w₂) w₁ (by omega) z :=
        funext fun i => hyz _ (Or.inr (by dsimp [embedFin]; omega))
      have h2 : sliceBlock (w := 2) (w₁ + w₂) (by omega) y = sliceBlock (w := 2) (w₁ + w₂) (by omega) z :=
        funext fun i => hyz _ (Or.inr (by dsimp [embedFin]; omega))
      rw [h1, h2]
  let Φ : Amp W := fun y =>
    ψ₁ (sliceBlock 0 (by omega) y) *
    ψ₂ (sliceBlock w₁ (by omega) y) *
    (if sliceBlock (w := 2) (w₁ + w₂) (by omega) y = 0 then (1 : ℂ) else 0)
  have hblock2 :
      runQ (C₂.gates.map (shiftGate (W := W) w₁ (by omega)))
        (runQ (C₁.gates.map (shiftGate (W := W) 0 (by omega))) (ket b1)) = Φ := by
    rw [hblock1, runQ_shift_factor]
    · funext y; dsimp only [Φ, ψ₂]; ring
    · intro y z hyz
      have h0 : sliceBlock (w := w₁) 0 (by omega) y = sliceBlock (w := w₁) 0 (by omega) z :=
        funext fun i => hyz _ (Or.inl (by dsimp [embedFin]; omega))
      have h2 : sliceBlock (w := 2) (w₁ + w₂) (by omega) y = sliceBlock (w := 2) (w₁ + w₂) (by omega) z :=
        funext fun i => hyz _ (Or.inr (by dsimp [embedFin]; omega))
      rw [h0, h2]
  have hrun_all :
      runQ (andCircuit C₁ C₂).gates (ket b0) =
        runQ ((andNands (W := W) w₁ w₂ C₁.output C₂.output (by omega)).map QGate.rnand) Φ := by
    simp only [andCircuit, runQ_append]
    change runQ ((andNands (W := W) w₁ w₂ C₁.output C₂.output (by omega)).map QGate.rnand)
      (runQ (C₂.gates.map (shiftGate (W := W) w₁ (by omega)))
        (runQ (C₁.gates.map (shiftGate (W := W) 0 (by omega)))
          (runQ (fanoutGatesAux (W := W) w₁ n (by omega) (by omega)) (ket b0)))) = _
    rw [hfan]
    change runQ _ (runQ _ (runQ _ (ket b1))) = _
    rw [hblock2]
  have hstep1 : acceptance (fun n => andCircuit (F₁ n) (F₂ n)) x =
      probOne (⟨w₁ + w₂ + 1, by omega⟩ : Fin W)
        (runQ ((andNands (W := W) w₁ w₂ C₁.output C₂.output (by omega)).map QGate.rnand) Φ) := by
    exact congrArg (probOne (⟨w₁ + w₂ + 1, by omega⟩ : Fin W)) hrun_all
  rw [hstep1, runQ_rnands]
  change probOne (⟨w₁ + w₂ + 1, by omega⟩ : Fin W) _ = probOne C₁.output ψ₁ * probOne C₂.output ψ₂
  unfold probOne
  rw [← Equiv.sum_comp (nandsPerm (andNands (W := W) w₁ w₂ C₁.output C₂.output (by omega)))]
  have hsymm :
      (∑ z : Bits W,
        if (nandsPerm (andNands (W := W) w₁ w₂ C₁.output C₂.output (by omega)) z) ⟨w₁ + w₂ + 1, by omega⟩ = 1
        then Complex.normSq (Φ ((nandsPerm (andNands (W := W) w₁ w₂ C₁.output C₂.output (by omega))).symm
          (nandsPerm (andNands (W := W) w₁ w₂ C₁.output C₂.output (by omega)) z)))
        else 0) =
      ∑ z : Bits W,
        if (nandsPerm (andNands (W := W) w₁ w₂ C₁.output C₂.output (by omega)) z) ⟨w₁ + w₂ + 1, by omega⟩ = 1
        then Complex.normSq (Φ z)
        else 0 := by
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Equiv.symm_apply_apply]
  rw [hsymm, ← Equiv.sum_comp (split2Equiv w₁ w₂ W hW).symm]
  simp_rw [Fintype.sum_prod_type]
  let ns1 (y : Bits w₁) : ℝ := Complex.normSq (ψ₁ y)
  let ns2 (y : Bits w₂) : ℝ := Complex.normSq (ψ₂ y)
  have hinner :
      (∑ y1 : Bits w₁, ∑ y2 : Bits w₂, ∑ u : Bits 2,
        if (nandsPerm (andNands w₁ w₂ C₁.output C₂.output (by omega))
            ((split2Equiv w₁ w₂ W hW).symm (y1, y2, u))) ⟨w₁ + w₂ + 1, by omega⟩ = 1
        then Complex.normSq (Φ ((split2Equiv w₁ w₂ W hW).symm (y1, y2, u)))
        else 0) =
      ∑ y1 : Bits w₁, ∑ y2 : Bits w₂,
        (ind (y1 C₁.output) * ns1 y1) * (ind (y2 C₂.output) * ns2 y2) := by
    refine Finset.sum_congr rfl (fun y1 _ => Finset.sum_congr rfl (fun y2 _ => ?_))
    rw [Finset.sum_eq_single (0 : Bits 2)]
    · let z := (split2Equiv w₁ w₂ W hW).symm (y1, y2, 0)
      have hs0 : sliceBlock 0 (by omega) z = y1 := split2_symm_slice0 hW y1 y2 0
      have hs1 : sliceBlock w₁ (by omega) z = y2 := split2_symm_slice1 hW y1 y2 0
      have hs2 : sliceBlock (w := 2) (w₁ + w₂) (by omega) z = 0 := split2_symm_slice2 hW y1 y2 0
      have hz0 : ∀ r : Fin 2, z ⟨w₁ + w₂ + r.val, by omega⟩ = 0 := fun r => congrFun hs2 r
      have hev := andNands_eval w₁ w₂ C₁.output C₂.output (by omega) z hz0
      have ha0 : z ⟨C₁.output.val, by omega⟩ = y1 C₁.output := by
        have hidx : (⟨C₁.output.val, by omega⟩ : Fin W) = embedFin 0 (by omega) C₁.output :=
          Fin.ext (by dsimp [embedFin]; omega)
        rw [hidx]
        exact congrFun hs0 C₁.output
      have ha1 : z ⟨w₁ + C₂.output.val, by omega⟩ = y2 C₂.output := congrFun hs1 C₂.output
      rw [ha0, ha1] at hev
      have hphi : Complex.normSq (Φ z) = ns1 y1 * ns2 y2 := by
        dsimp only [Φ, ns1, ns2]
        rw [hs0, hs1, hs2, if_pos rfl, mul_one, normSq_mul']
      change (if (nandsPerm (andNands w₁ w₂ C₁.output C₂.output (by omega)) z)
          ⟨w₁ + w₂ + 1, by omega⟩ = 1
        then Complex.normSq (Φ z) else 0) = _
      rw [hphi]
      have hite :
          (if (nandsPerm (andNands w₁ w₂ C₁.output C₂.output (by omega)) z)
              ⟨w₁ + w₂ + 1, by omega⟩ = 1
           then ns1 y1 * ns2 y2 else 0) =
          (if y1 C₁.output = 1 ∧ y2 C₂.output = 1 then (1 : ℝ) else 0) * (ns1 y1 * ns2 y2) := by
        by_cases hand : y1 C₁.output = 1 ∧ y2 C₂.output = 1
        · rw [if_pos (hev.mpr hand), if_pos hand, one_mul]
        · rw [if_neg (mt hev.mp hand), if_neg hand, zero_mul]
      rw [hite, ind_and]
      ring
    · intro u _ hu
      have hs2 : sliceBlock (w₁ + w₂) (by omega) ((split2Equiv w₁ w₂ W hW).symm (y1, y2, u)) = u :=
        split2_symm_slice2 hW y1 y2 u
      simp [Φ, hs2, hu, Complex.normSq_apply]
    · simp
  rw [hinner, double_sum_factor]
  have hp1 : (∑ y : Bits w₁, ind (y C₁.output) * ns1 y) =
      ∑ y : Bits w₁, if y C₁.output = 1 then Complex.normSq (ψ₁ y) else 0 := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hy : y C₁.output = 1 <;> simp [ind, hy, ns1]
  have hp2 : (∑ y : Bits w₂, ind (y C₂.output) * ns2 y) =
      ∑ y : Bits w₂, if y C₂.output = 1 then Complex.normSq (ψ₂ y) else 0 := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hy : y C₂.output = 1 <;> simp [ind, hy, ns2]
  rw [hp1, hp2]

private theorem andCircuit_uniform {F₁ F₂ : ∀ n, Program QGate n}
    (hF₁ : Uniform F₁ QGate.code) (hF₂ : Uniform F₂ QGate.code) :
    Uniform (fun n => andCircuit (F₁ n) (F₂ n)) QGate.code := by
  let inp (n : ℕ) : Word := List.replicate n true
  let k₁ (n : ℕ) : ℕ := (F₁ n).ancillas
  let o₁ (n : ℕ) : ℕ := (F₁ n).output.val
  let m₁ (n : ℕ) : ℕ := (F₁ n).gates.length
  let G₁ (n : ℕ) : Word := (F₁ n).gates.flatMap QGate.code
  let k₂ (n : ℕ) : ℕ := (F₂ n).ancillas
  let o₂ (n : ℕ) : ℕ := (F₂ n).output.val
  let m₂ (n : ℕ) : ℕ := (F₂ n).gates.length
  let G₂ (n : ℕ) : Word := (F₂ n).gates.flatMap QGate.code
  have h_c1 : BindTM.PC inp (fun n => Lang.enc [k₁ n, o₁ n, m₁ n] (G₁ n)) := by
    have hEq (n : ℕ) : (F₁ n).code QGate.code = Lang.enc [k₁ n, o₁ n, m₁ n] (G₁ n) := by
      simp only [k₁, o₁, m₁, G₁, Program.code, Lang.enc, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
    simpa only [inp, hEq] using PairSim.clean hF₁
  have h_c2 : BindTM.PC inp (fun n => Lang.enc [k₂ n, o₂ n, m₂ n] (G₂ n)) := by
    have hEq (n : ℕ) : (F₂ n).code QGate.code = Lang.enc [k₂ n, o₂ n, m₂ n] (G₂ n) := by
      simp only [k₂, o₂, m₂, G₂, Program.code, Lang.enc, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
    simpa only [inp, hEq] using PairSim.clean hF₂
  have h_n : BindTM.PC inp (fun n => field n) := by
    simpa only [inp, field, List.nil_append] using CG.clean_wrap inp [] [false]
  have h_nc1 : BindTM.PC inp (fun n => Lang.enc [n, k₁ n, o₁ n, m₁ n] (G₁ n)) := by
    have hEq (n : ℕ) :
        field n ++ Lang.enc [k₁ n, o₁ n, m₁ n] (G₁ n) =
          Lang.enc [n, k₁ n, o₁ n, m₁ n] (G₁ n) := by
      simp only [Lang.enc, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    simpa only [hEq] using concatPC h_n h_c1
  have h_hdr1 : BindTM.PC inp (fun n => Lang.enc [n, k₁ n, o₁ n, m₁ n] []) :=
    BindTM.seqC h_nc1 (dropTail4 (fun n => n) k₁ o₁ m₁ G₁)
  have h_hdr2 : BindTM.PC inp (fun n => Lang.enc [k₂ n, o₂ n, m₂ n] []) :=
    BindTM.seqC h_c2 (dropTail3 k₂ o₂ m₂ G₂)
  have h_hdr12 : BindTM.PC inp (fun n => Lang.enc [n, k₁ n, o₁ n, m₁ n, k₂ n, o₂ n, m₂ n] []) := by
    have hEq (n : ℕ) :
        Lang.enc [n, k₁ n, o₁ n, m₁ n] [] ++ Lang.enc [k₂ n, o₂ n, m₂ n] [] =
          Lang.enc [n, k₁ n, o₁ n, m₁ n, k₂ n, o₂ n, m₂ n] [] := by
      simp only [Lang.enc, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    simpa only [hEq] using concatPC h_hdr1 h_hdr2
  let eW1 : Lang.Env → ℕ := fun v => Lang.read 0 v + Lang.read 1 v
  have hW1 : Lang.Num eW1 := (Lang.Num.var 0).add (Lang.Num.var 1)
  let eW2 : Lang.Env → ℕ := fun v => Lang.read 0 v + Lang.read 4 v
  have hW2 : Lang.Num eW2 := (Lang.Num.var 0).add (Lang.Num.var 4)
  let eW12 : Lang.Env → ℕ := fun v => eW1 v + eW2 v
  have hW12 : Lang.Num eW12 := hW1.add hW2
  have p_head : BindTM.PC inp (fun n =>
      field (n + k₁ n + k₂ n + 2) ++
      field ((n + k₁ n) + (n + k₂ n) + 1) ++
      field (n + m₁ n + m₂ n + 2)) := by
    let fAnc : Lang.Env → ℕ := fun v => ((Lang.read 0 v + Lang.read 1 v) + Lang.read 4 v) + 2
    let fOut : Lang.Env → ℕ := fun v => eW12 v + 1
    let fCnt : Lang.Env → ℕ := fun v => ((Lang.read 0 v + Lang.read 3 v) + Lang.read 6 v) + 2
    have hfAnc : Lang.Num fAnc :=
      (((Lang.Num.var 0).add (.var 1)).add (.var 4)).add (.const 2)
    have hfOut : Lang.Num fOut := hW12.add (.const 1)
    have hfCnt : Lang.Num fCnt :=
      (((Lang.Num.var 0).add (.var 3)).add (.var 6)).add (.const 2)
    have hr := Gap.regs 7
      (fun n => [n, k₁ n, o₁ n, m₁ n, k₂ n, o₂ n, m₂ n]) (fun _ => rfl) (fun _ => [])
      [fAnc, fOut, fCnt]
      (by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]
        exact ⟨hfAnc, hfOut, hfCnt⟩)
    have hEq (n : ℕ) :
        Lang.enc ([fAnc, fOut, fCnt].map (fun f => f [n, k₁ n, o₁ n, m₁ n, k₂ n, o₂ n, m₂ n])) [] =
          field (n + k₁ n + k₂ n + 2) ++
          field ((n + k₁ n) + (n + k₂ n) + 1) ++
          field (n + m₁ n + m₂ n + 2) := by
      simp only [Lang.enc, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
      rfl
    exact BindTM.seqC h_hdr12 (by simpa only [hEq] using hr)
  have p_fan : BindTM.PC inp (fun n => (List.range n).flatMap (fun j => cnotCode j (n + k₁ n))) := by
    have hr := Gap.regs 7
      (fun n => [n, k₁ n, o₁ n, m₁ n, k₂ n, o₂ n, m₂ n]) (fun _ => rfl) (fun _ => [])
      [Lang.read 0, eW1]
      (by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]
        exact ⟨Lang.Num.var 0, hW1⟩)
    have hEq (n : ℕ) :
        Lang.enc ([Lang.read 0, eW1].map (fun f => f [n, k₁ n, o₁ n, m₁ n, k₂ n, o₂ n, m₂ n])) [] =
          field n ++ field (n + k₁ n) := by
      simp only [Lang.enc, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
      rfl
    exact BindTM.seqC h_hdr12 (BindTM.seqC (by simpa only [hEq] using hr)
      (fanoutPC (fun n => n) (fun n => n + k₁ n)))
  have p_g1 : BindTM.PC inp G₁ :=
    BindTM.seqC h_c1 (Gap.wipe_regs 3 (fun n => [k₁ n, o₁ n, m₁ n]) (fun _ => rfl) G₁)
  have p_g2 : BindTM.PC inp (fun n => (F₂ n).gates.flatMap (shiftCode (n + k₁ n))) := by
    have h_m2 : BindTM.PC inp (fun n => field (m₂ n)) := by
      have hr := Gap.regs 3 (fun n => [k₂ n, o₂ n, m₂ n]) (fun _ => rfl) (fun _ => [])
        [Lang.read 2]
        (by
          simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
            and_true]
          exact Lang.Num.var 2)
      have hEq (n : ℕ) :
          Lang.enc ([Lang.read 2].map (fun f => f [k₂ n, o₂ n, m₂ n])) [] = field (m₂ n) := by
        simp only [Lang.enc, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        rfl
      exact BindTM.seqC h_hdr2 (by simpa only [hEq] using hr)
    have h_w1 : BindTM.PC inp (fun n => field (n + k₁ n)) := by
      have hr := Gap.regs 4 (fun n => [n, k₁ n, o₁ n, m₁ n]) (fun _ => rfl) (fun _ => [])
        [eW1]
        (by
          simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
            and_true]
          exact hW1)
      have hEq (n : ℕ) :
          Lang.enc ([eW1].map (fun f => f [n, k₁ n, o₁ n, m₁ n])) [] = field (n + k₁ n) := by
        simp only [Lang.enc, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        rfl
      exact BindTM.seqC h_hdr1 (by simpa only [hEq] using hr)
    have h_raw2 : BindTM.PC inp G₂ :=
      BindTM.seqC h_c2 (Gap.wipe_regs 3 (fun n => [k₂ n, o₂ n, m₂ n]) (fun _ => rfl) G₂)
    have h_arg2 : BindTM.PC inp
        (fun n => field (F₂ n).gates.length ++ field (n + k₁ n) ++ (F₂ n).gates.flatMap QGate.code) :=
      concatPC (concatPC h_m2 h_w1) h_raw2
    exact BindTM.seqC h_arg2
      (shiftGatesPC (fun n => n + (F₂ n).ancillas) (fun n => n + k₁ n) (fun n => (F₂ n).gates))
  have p_and : BindTM.PC inp (fun n => andCode (n + k₁ n) (n + k₂ n) (o₁ n) (o₂ n)) := by
    let fs : List (Lang.Env → ℕ) :=
      [ fun _ => 0, Lang.read 2, fun v => eW1 v + Lang.read 5 v, eW12,
        fun _ => 0, eW12, eW12, fun v => eW12 v + 1 ]
    have hfs : ∀ f ∈ fs, Lang.Num f := by
      simp only [fs, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨.const 0, .var 2, hW1.add (.var 5), hW12,
             .const 0, hW12, hW12, hW12.add (.const 1)⟩
    have hr := Gap.regs 7
      (fun n => [n, k₁ n, o₁ n, m₁ n, k₂ n, o₂ n, m₂ n]) (fun _ => rfl) (fun _ => []) fs hfs
    have hEq (n : ℕ) :
        Lang.enc (fs.map (fun f => f [n, k₁ n, o₁ n, m₁ n, k₂ n, o₂ n, m₂ n])) [] =
          andCode (n + k₁ n) (n + k₂ n) (o₁ n) (o₂ n) := by
      simp only [Lang.enc, List.append_nil]
      rfl
    exact BindTM.seqC h_hdr12 (by simpa only [hEq] using hr)
  have hall := concatPC p_head (concatPC p_fan (concatPC p_g1 (concatPC p_g2 p_and)))
  have hcode (n : ℕ) :
      (field (n + k₁ n + k₂ n + 2) ++
       field ((n + k₁ n) + (n + k₂ n) + 1) ++
       field (n + m₁ n + m₂ n + 2)) ++
        ((List.range n).flatMap (fun j => cnotCode j (n + k₁ n)) ++
        (G₁ n ++
        ((F₂ n).gates.flatMap (shiftCode (n + k₁ n)) ++
        andCode (n + k₁ n) (n + k₂ n) (o₁ n) (o₂ n)))) =
      (andCircuit (F₁ n) (F₂ n)).code QGate.code := by
    rw [andCircuit_code]
    simp only [k₁, o₁, m₁, G₁, k₂, o₂, m₂, G₂, List.append_assoc]
  have hall' : BindTM.PC inp (fun n => (andCircuit (F₁ n) (F₂ n)).code QGate.code) := by
    rwa [show (fun n =>
      (field (n + k₁ n + k₂ n + 2) ++
       field ((n + k₁ n) + (n + k₂ n) + 1) ++
       field (n + m₁ n + m₂ n + 2)) ++
        ((List.range n).flatMap (fun j => cnotCode j (n + k₁ n)) ++
        (G₁ n ++
        ((F₂ n).gates.flatMap (shiftCode (n + k₁ n)) ++
        andCode (n + k₁ n) (n + k₂ n) (o₁ n) (o₂ n))))) =
      (fun n => (andCircuit (F₁ n) (F₂ n)).code QGate.code) from funext hcode] at hall
  exact pc_to_poly (by simpa only [inp] using hall')

private theorem majPoly_twice_ge {p : ℝ} (hp : (2 : ℝ) / 3 ≤ p) (hp1 : p ≤ 1) :
    (16400 : ℝ) / 19683 ≤ majPoly (majPoly p) := by
  have h1 : (20 : ℝ) / 27 ≤ majPoly p := by
    calc (20 : ℝ) / 27 = majPoly ((2 : ℝ) / 3) := by norm_num [majPoly]
      _ ≤ majPoly p := majPoly_mono (by norm_num) hp hp1
  have h2 : majPoly p ≤ 1 := by
    calc majPoly p ≤ majPoly 1 := majPoly_mono (by linarith) hp1 le_rfl
      _ = 1 := by norm_num [majPoly]
  calc (16400 : ℝ) / 19683 = majPoly ((20 : ℝ) / 27) := by norm_num [majPoly]
    _ ≤ majPoly (majPoly p) := majPoly_mono (by norm_num) h1 h2

private theorem majPoly_twice_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ (1 : ℝ) / 3) :
    majPoly (majPoly p) ≤ (3283 : ℝ) / 19683 := by
  have h0 : 0 ≤ majPoly p := by
    calc (0 : ℝ) = majPoly 0 := by norm_num [majPoly]
      _ ≤ majPoly p := majPoly_mono le_rfl hp0 (by linarith)
  have h1 : majPoly p ≤ (7 : ℝ) / 27 := by
    calc majPoly p ≤ majPoly ((1 : ℝ) / 3) := majPoly_mono hp0 hp (by norm_num)
      _ = (7 : ℝ) / 27 := by norm_num [majPoly]
  calc majPoly (majPoly p) ≤ majPoly ((7 : ℝ) / 27) :=
        majPoly_mono h0 h1 (by norm_num)
    _ = (3283 : ℝ) / 19683 := by norm_num [majPoly]

private theorem main_and :
    ∀ L₁ L₂ : DecisionLanguage, L₁ ∈ BQP → L₂ ∈ BQP → L₁ ⊓ L₂ ∈ BQP := by
  rintro L₁ L₂ ⟨F₁, hU₁, hS₁, hA₁⟩ ⟨F₂, hU₂, hS₂, hA₂⟩
  let G₁ : ∀ n, Program QGate n := fun n => amp3 (amp3 (F₁ n))
  let G₂ : ∀ n, Program QGate n := fun n => amp3 (amp3 (F₂ n))
  have hUG₁ : Uniform G₁ QGate.code := amp3_uniform (amp3_uniform hU₁)
  have hUG₂ : Uniform G₂ QGate.code := amp3_uniform (amp3_uniform hU₂)
  have hSG₁ : PolySize G₁ := amp3_polySize (amp3_polySize hS₁)
  have hSG₂ : PolySize G₂ := amp3_polySize (amp3_polySize hS₂)
  refine ⟨fun n => andCircuit (G₁ n) (G₂ n),
    andCircuit_uniform hUG₁ hUG₂,
    andCircuit_polySize hSG₁ hSG₂,
    fun x => ?_⟩
  rw [andCircuit_acceptance]
  have hG1 : acceptance G₁ x = majPoly (majPoly (acceptance F₁ x)) := by
    change acceptance (fun n => amp3 (amp3 (F₁ n))) x = _
    rw [amp3_acceptance (fun n => amp3 (F₁ n)) x, amp3_acceptance F₁ x]
  have hG2 : acceptance G₂ x = majPoly (majPoly (acceptance F₂ x)) := by
    change acceptance (fun n => amp3 (amp3 (F₂ n))) x = _
    rw [amp3_acceptance (fun n => amp3 (F₂ n)) x, amp3_acceptance F₂ x]
  obtain ⟨hF1_0, hF1_1⟩ := acceptance_mem_unitInterval F₁ x
  obtain ⟨hF2_0, hF2_1⟩ := acceptance_mem_unitInterval F₂ x
  obtain ⟨hG1_0, hG1_1⟩ := acceptance_mem_unitInterval G₁ x
  obtain ⟨hG2_0, hG2_1⟩ := acceptance_mem_unitInterval G₂ x
  have h1acc := hA₁ x
  have h2acc := hA₂ x
  constructor
  · intro hx
    have hx12 : x ∈ L₁ ∧ x ∈ L₂ := hx
    have hp1 : (16400 : ℝ) / 19683 ≤ acceptance G₁ x := by
      rw [hG1]
      exact majPoly_twice_ge (h1acc.1 hx12.1) hF1_1
    have hp2 : (16400 : ℝ) / 19683 ≤ acceptance G₂ x := by
      rw [hG2]
      exact majPoly_twice_ge (h2acc.1 hx12.2) hF2_1
    calc (2 : ℝ) / 3 ≤ ((16400 : ℝ) / 19683) * ((16400 : ℝ) / 19683) := by norm_num
      _ ≤ acceptance G₁ x * acceptance G₂ x :=
        mul_le_mul hp1 hp2 (by norm_num) hG1_0
  · intro hx
    have hnot : ¬ (x ∈ L₁ ∧ x ∈ L₂) := hx
    by_cases h1 : x ∈ L₁
    · have h2 : x ∉ L₂ := fun h2 => hnot ⟨h1, h2⟩
      have hp2 : acceptance G₂ x ≤ (3283 : ℝ) / 19683 := by
        rw [hG2]
        exact majPoly_twice_le hF2_0 (h2acc.2 h2)
      calc acceptance G₁ x * acceptance G₂ x
          ≤ 1 * ((3283 : ℝ) / 19683) :=
            mul_le_mul hG1_1 hp2 hG2_0 (by norm_num)
        _ ≤ (1 : ℝ) / 3 := by norm_num
    · have hp1 : acceptance G₁ x ≤ (3283 : ℝ) / 19683 := by
        rw [hG1]
        exact majPoly_twice_le hF1_0 (h1acc.2 h1)
      calc acceptance G₁ x * acceptance G₂ x
          ≤ ((3283 : ℝ) / 19683) * 1 :=
            mul_le_mul hp1 hG2_1 hG2_0 (by norm_num)
        _ ≤ (1 : ℝ) / 3 := by norm_num

end QuantumAnd

end Inter

private theorem main_or :
    ∀ L₁ L₂ : PEqualBQP.UniformLanguages.DecisionLanguage,
      L₁ ∈ PEqualBQP.UniformLanguages.BQP →
      L₂ ∈ PEqualBQP.UniformLanguages.BQP →
      L₁ ⊔ L₂ ∈ PEqualBQP.UniformLanguages.BQP := by
  intro L₁ L₂ h₁ h₂
  have hc₁ : L₁ᶜ ∈ PEqualBQP.UniformLanguages.BQP := Compl.main L₁ h₁
  have hc₂ : L₂ᶜ ∈ PEqualBQP.UniformLanguages.BQP := Compl.main L₂ h₂
  have hi : L₁ᶜ ⊓ L₂ᶜ ∈ PEqualBQP.UniformLanguages.BQP := Inter.QuantumAnd.main_and L₁ᶜ L₂ᶜ hc₁ hc₂
  have hci : (L₁ᶜ ⊓ L₂ᶜ)ᶜ ∈ PEqualBQP.UniformLanguages.BQP := Compl.main (L₁ᶜ ⊓ L₂ᶜ) hi
  simpa only [compl_inf, compl_compl] using hci

end PEqualBQP.Outside.L_end_25.U

theorem PEqualBQP.Outside.L_end_25 : ∀ L₁ L₂ : PEqualBQP.UniformLanguages.DecisionLanguage, L₁ ∈ PEqualBQP.UniformLanguages.BQP → L₂ ∈ PEqualBQP.UniformLanguages.BQP → (L₁ \ L₂) ∈ PEqualBQP.UniformLanguages.BQP ∧ ((L₁ \ L₂) ⊔ (L₂ \ L₁)) ∈ PEqualBQP.UniformLanguages.BQP := by
  intro L₁ L₂ h₁ h₂
  have d : ∀ A B : PEqualBQP.UniformLanguages.DecisionLanguage,
      A ∈ PEqualBQP.UniformLanguages.BQP → B ∈ PEqualBQP.UniformLanguages.BQP →
        A \ B ∈ PEqualBQP.UniformLanguages.BQP := by
    intro A B hA hB
    have := PEqualBQP.Outside.L_end_25.U.Inter.QuantumAnd.main_and A Bᶜ hA
      (PEqualBQP.Outside.L_end_25.U.Compl.main B hB)
    rwa [sdiff_eq]
  exact ⟨d _ _ h₁ h₂, PEqualBQP.Outside.L_end_25.U.main_or _ _ (d _ _ h₁ h₂) (d _ _ h₂ h₁)⟩
