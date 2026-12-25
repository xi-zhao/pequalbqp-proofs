import PEqualBQP.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace PEqualBQP.Outside.L_child_1f5a763ae99035ce9f9acf81397eac6c087df6a3c86128773b27db4f3a5fe0b5

open PEqualBQP.UniformLanguages
open Turing

section CoreHelpers

abbrev tick {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (v : Option (TM0.Cfg Γ Λ)) : Option (TM0.Cfg Γ Λ) := v.bind (TM0.step M)

def ReachesIn {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (c₁ c₂ : TM0.Cfg Γ Λ) (t : ℕ) : Prop :=
  ∃ k ≤ t, (tick M)^[k] (some c₁) = some c₂

lemma ReachesIn.refl {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (c : TM0.Cfg Γ Λ) : ReachesIn M c c 0 := ⟨0, le_rfl, rfl⟩

lemma ReachesIn.step {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] {M : TM0.Machine Γ Λ}
    {c₁ c₂ : TM0.Cfg Γ Λ} (h : TM0.step M c₁ = some c₂) : ReachesIn M c₁ c₂ 1 :=
  ⟨1, le_rfl, by simpa [tick] using h⟩

lemma ReachesIn.trans {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] {M : TM0.Machine Γ Λ}
    {c₁ c₂ c₃ : TM0.Cfg Γ Λ} {t₁ t₂ : ℕ}
    (h₁ : ReachesIn M c₁ c₂ t₁) (h₂ : ReachesIn M c₂ c₃ t₂) :
    ReachesIn M c₁ c₃ (t₁ + t₂) := by
  rcases h₁ with ⟨k₁, hk₁, he₁⟩; rcases h₂ with ⟨k₂, hk₂, he₂⟩
  exact ⟨k₂ + k₁, by omega, by rw [Function.iterate_add_apply, he₁, he₂]⟩

lemma ReachesIn.mono {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] {M : TM0.Machine Γ Λ}
    {c₁ c₂ : TM0.Cfg Γ Λ} {t₁ t₂ : ℕ}
    (h : ReachesIn M c₁ c₂ t₁) (hle : t₁ ≤ t₂) : ReachesIn M c₁ c₂ t₂ := by
  rcases h with ⟨k, hk, he⟩; exact ⟨k, le_trans hk hle, he⟩

lemma rstep {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] {M : TM0.Machine Γ Λ}
    {c₁ c₃ : TM0.Cfg Γ Λ} {t : ℕ} (ht : 0 < t)
    (h : ∀ M₀, M₀ = M → match TM0.step M c₁ with | none => False | some c₂ => ReachesIn M₀ c₂ c₃ (t - 1)) :
    ReachesIn M c₁ c₃ t := by
  have h' := h M rfl
  cases hs : TM0.step M c₁ with
  | none => rw [hs] at h'; exact False.elim h'
  | some c₂ => rw [hs] at h'; exact ((ReachesIn.step hs).trans h').mono (by omega)

lemma rtrans {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] {M : TM0.Machine Γ Λ}
    {c₁ c₂ c₃ : TM0.Cfg Γ Λ} {t₁ t : ℕ} (ht : t₁ ≤ t)
    (h₁ : ReachesIn M c₁ c₂ t₁) (h₂ : ReachesIn M c₂ c₃ (t - t₁)) :
    ReachesIn M c₁ c₃ t :=
  (h₁.trans h₂).mono (by omega)

lemma reachesIn_to_outputsWithin {s : ℕ} {M : Machine s} {inp out : Word}
    {z : TM0.Cfg (Option Bool) (Fin (s + 1))} {t : ℕ}
    (hr : ReachesIn M (TM0.init (inp.map some)) z t)
    (hhalt : TM0.step M z = none) (hout : z.Tape.right₀ = ListBlank.mk (out.map some)) :
    OutputsWithin M inp out t := by
  rcases hr with ⟨k, hk, he⟩; exact ⟨z, ⟨⟨⟨k, he⟩, hk⟩⟩, hhalt, hout⟩

lemma listBlank_append_singleton_right {Γ : Type*} [Inhabited Γ] (xs : List Γ) (a : Γ)
    (R : ListBlank Γ) : ListBlank.append (xs ++ [a]) R = ListBlank.append xs (R.cons a) := by
  induction xs with | nil => rfl | cons x xs ih => simp [ListBlank.append, ih]

lemma listBlank_mk_append_default {Γ : Type*} [Inhabited Γ] (xs : List Γ) :
    ListBlank.mk (xs ++ [default]) = ListBlank.mk xs :=
  (Quotient.sound' (Or.inl ⟨1, rfl⟩)).symm

lemma listBlank_cons_default_empty {Γ : Type*} [Inhabited Γ] :
    ListBlank.cons (default : Γ) (ListBlank.mk []) = ListBlank.mk [] :=
  (Quotient.sound' (Or.inl ⟨1, rfl⟩)).symm

@[simp] lemma option_default_eq_none : (default : Option Bool) = none := rfl
@[simp] lemma listBlank_mk_singleton_none :
    ListBlank.mk [(none : Option Bool)] = ListBlank.mk [] := listBlank_cons_default_empty
@[simp] lemma listBlank_cons_none_empty :
    ListBlank.cons (none : Option Bool) (ListBlank.mk []) = ListBlank.mk [] := listBlank_cons_default_empty

lemma scanRight {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (q : Λ) (p : Γ → Bool)
    (hstep : ∀ a, p a = true → M q a = some (q, .move .right)) :
    ∀ (ys : List Γ), (∀ y ∈ ys, p y = true) → ∀ (L R : ListBlank Γ),
      (tick M)^[ys.length] (some ⟨q, Tape.mk' L (ListBlank.append ys R)⟩) =
        some ⟨q, Tape.mk' (ListBlank.append ys.reverse L) R⟩ := by
  intro ys; induction ys with
  | nil => intro _ L R; rfl
  | cons y ys ih =>
    intro hy L R
    have h1 : tick M (some ⟨q, Tape.mk' L (ListBlank.append (y :: ys) R)⟩) =
        some ⟨q, Tape.mk' (L.cons y) (ListBlank.append ys R)⟩ := by
      simp [tick, TM0.step, ListBlank.append, hstep y (hy y List.mem_cons_self)]
    rw [List.length_cons, Function.iterate_succ_apply, h1]
    simpa [List.reverse_cons, listBlank_append_singleton_right] using
      ih (fun x hx => hy x (List.mem_cons_of_mem _ hx)) (L.cons y) R

lemma scanLeft {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (q : Λ) (p : Γ → Bool)
    (hstep : ∀ a, p a = true → M q a = some (q, .move .left)) :
    ∀ (ys : List Γ), (∀ y ∈ ys, p y = true) → ∀ (L R : ListBlank Γ),
      (tick M)^[ys.length] (some ⟨q, (Tape.mk' (ListBlank.append ys.reverse L) R).move .left⟩) =
        some ⟨q, (Tape.mk' L (ListBlank.append ys R)).move .left⟩ := by
  intro ys; refine List.reverseRecOn ys (fun _ _ _ => rfl) ?_
  intro ys' y ih hy L R
  have h1 : (Tape.mk' (ListBlank.append (ys' ++ [y]).reverse L) R).move .left =
      Tape.mk' (ListBlank.append ys'.reverse L) (R.cons y) := by
    simp [List.reverse_append, ListBlank.append]
  have hs1 : tick M (some ⟨q, Tape.mk' (ListBlank.append ys'.reverse L) (R.cons y)⟩) =
      some ⟨q, (Tape.mk' (ListBlank.append ys'.reverse L) (R.cons y)).move .left⟩ := by
    simp [tick, TM0.step, hstep y (hy y (by simp))]
  rw [List.length_append, List.length_singleton, Function.iterate_succ_apply, h1, hs1]
  simpa [listBlank_append_singleton_right] using
    ih (fun x hx => hy x (by simp [hx])) L (R.cons y)

lemma tick_none_iter {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) :
    ∀ n, (tick M)^[n] none = none
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply]; exact tick_none_iter M n

lemma relabel_polyTransduces {ι : Type} {inp out : ι → Word}
    {Λ : Type} [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine (Option Bool) Λ) (c k : ℕ)
    (h : ∀ i, ∃ z, ReachesIn M (TM0.init ((inp i).map some)) z (c * ((inp i).length + 1) ^ k) ∧
      TM0.step M z = none ∧ z.Tape.right₀ = ListBlank.mk ((out i).map some)) :
    PolyTransduces inp out := by
  classical
  have hpos : 0 < Fintype.card Λ := Fintype.card_pos
  let s := Fintype.card Λ - 1
  let e₀ : Λ ≃ Fin (s + 1) := Fintype.equivFinOfCardEq (by omega)
  let e : Λ ≃ Fin (s + 1) := e₀.trans (Equiv.swap (e₀ default) 0)
  have he0 : e default = 0 := by simp [e]
  let M' : Machine s := fun q a => (M (e.symm q) a).map (Prod.map e id)
  have hstep_map : ∀ c₁ : TM0.Cfg (Option Bool) Λ,
      TM0.step M' ⟨e c₁.q, c₁.Tape⟩ = (TM0.step M c₁).map (fun c₂ => ⟨e c₂.q, c₂.Tape⟩) := by
    intro ⟨q, T⟩; simp only [TM0.step, M', Equiv.symm_apply_apply]
    cases M q T.head with
    | none => rfl
    | some qa => rcases qa with ⟨q', act⟩; cases act <;> rfl
  have hiter_map : ∀ m (c₁ c₂ : TM0.Cfg (Option Bool) Λ),
      (tick M)^[m] (some c₁) = some c₂ →
      (tick M')^[m] (some ⟨e c₁.q, c₁.Tape⟩) = some ⟨e c₂.q, c₂.Tape⟩ := by
    intro m; induction m with
    | zero => intro c₁ c₂ hm; simp only [Function.iterate_zero_apply, Option.some.injEq] at hm ⊢; subst hm; rfl
    | succ m ih =>
      intro c₁ c₂ hm; rw [Function.iterate_succ_apply] at hm ⊢
      cases hs : TM0.step M c₁ with
      | none => simp only [tick, Option.bind_some, hs] at hm; rw [tick_none_iter] at hm; cases hm
      | some mid =>
        simp only [tick, Option.bind_some, hs] at hm
        have hs' : TM0.step M' ⟨e c₁.q, c₁.Tape⟩ = some ⟨e mid.q, mid.Tape⟩ := by rw [hstep_map, hs]; rfl
        simp only [tick, Option.bind_some, hs']; exact ih mid c₂ hm
  refine ⟨s, M', c, k, fun i => ?_⟩
  rcases h i with ⟨z, ⟨steps, hle, hev⟩, hhalt, hout⟩
  refine reachesIn_to_outputsWithin (z := ⟨e z.q, z.Tape⟩) ⟨steps, hle, ?_⟩ (by rw [hstep_map, hhalt]; rfl) hout
  let c₀ : TM0.Cfg (Option Bool) Λ := TM0.init ((inp i).map some)
  have hinit : (⟨e c₀.q, c₀.Tape⟩ : TM0.Cfg (Option Bool) (Fin (s + 1))) = TM0.init ((inp i).map some) := by
    show (⟨e default, Tape.mk₁ ((inp i).map some)⟩ : TM0.Cfg (Option Bool) (Fin (s + 1))) =
      ⟨(0 : Fin (s + 1)), Tape.mk₁ ((inp i).map some)⟩
    rw [he0]
  rw [← hinit]; exact hiter_map steps c₀ z hev

def RightSupport {Γ : Type*} [Inhabited Γ] (T : Tape Γ) (B : ℕ) : Prop :=
  ∀ i : ℕ, B ≤ i → T.nth (i : ℤ) = default

lemma rightSupport_init {Γ : Type*} [Inhabited Γ] (l : List Γ) :
    RightSupport (Tape.mk₁ l) l.length := by
  intro i hi; rw [Tape.mk₁, Tape.mk₂, Tape.mk'_nth_nat]; simp [ListBlank.nth_mk, List.getI_eq_default l hi]

lemma rightSupport_step {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] {M : TM0.Machine Γ Λ}
    {c₁ c₂ : TM0.Cfg Γ Λ} {B : ℕ}
    (hs : TM0.step M c₁ = some c₂) (hr : RightSupport c₁.Tape B) :
    RightSupport c₂.Tape (B + 1) := by
  simp only [TM0.step, Option.map_eq_some_iff] at hs
  rcases hs with ⟨⟨q', act⟩, _, rfl⟩; intro i hi
  cases act with
  | write a => simp only [Tape.write_nth]; rw [ite_eq_right (by omega : (i : ℤ) ≠ 0)]; exact hr i (by omega)
  | move d =>
    cases d with
    | right => rw [Tape.move_right_nth, show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by omega]; exact hr (i + 1) (by omega)
    | left => rw [Tape.move_left_nth, show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega]; exact hr (i - 1) (by omega)

lemma rightSupport_iter {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] {M : TM0.Machine Γ Λ} :
    ∀ (k : ℕ) {c₁ c₂ : TM0.Cfg Γ Λ} {B : ℕ},
      (tick M)^[k] (some c₁) = some c₂ → RightSupport c₁.Tape B → RightSupport c₂.Tape (B + k)
  | 0, _, _, _, he, hr => by simp only [Function.iterate_zero_apply, Option.some.injEq] at he; subst he; simpa using hr
  | k + 1, c₁, c₂, B, he, hr => by
    rw [Function.iterate_succ_apply] at he
    cases hs : TM0.step M c₁ with
    | none => simp only [tick, Option.bind_some, hs] at he; rw [tick_none_iter] at he; cases he
    | some mid =>
      simp only [tick, Option.bind_some, hs] at he
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rightSupport_iter k he (rightSupport_step hs hr)

lemma outputsWithin_length_le {s : ℕ} {M : Machine s} {inp out : Word} {t : ℕ}
    (h : OutputsWithin M inp out t) : out.length ≤ inp.length + t := by
  rcases h with ⟨z, ⟨⟨⟨k, he⟩, hle⟩⟩, _, hout⟩; dsimp only at hle
  have hr := rightSupport_iter k he (rightSupport_init (inp.map some)); rw [List.length_map] at hr
  by_contra hlt; have hlt' : inp.length + t < out.length := Nat.lt_of_not_ge hlt
  have h1 : z.Tape.nth ((inp.length + k : ℕ) : ℤ) = none := hr (inp.length + k) le_rfl
  have h2 := congrArg (fun lb => lb.nth (inp.length + k)) hout
  rw [Tape.right₀_nth, h1, ListBlank.nth_mk, List.getI_eq_getElem _ (by simp; omega)] at h2; simp at h2

end CoreHelpers

section BlockCompiler

structure AlphabetSpec (Γ : Type) [Fintype Γ] [Inhabited Γ] [DecidableEq Γ] where
  embed : Bool → Γ
  embed_ne_default : ∀ b, embed b ≠ default
  embed_ne : embed false ≠ embed true

variable {Γ Λ : Type} [Fintype Γ] [Inhabited Γ] [DecidableEq Γ] [Inhabited Λ]

abbrev blockSize (Γ : Type) [Fintype Γ] : ℕ := Fintype.card Γ
lemma blockSize_pos (Γ : Type) [Fintype Γ] [Inhabited Γ] : 0 < blockSize Γ := Fintype.card_pos

noncomputable def encVec (g : Γ) : Fin (blockSize Γ) → Option Bool :=
  if g = default then fun _ => none else fun j => some (decide (j = Fintype.equivFin Γ g))

lemma encVec_default : encVec (Γ := Γ) default = fun _ => none := by simp [encVec]
lemma encVec_isSome {g : Γ} (hg : g ≠ default) (j : Fin (blockSize Γ)) :
    (encVec g j).isSome = true := by simp [encVec, hg]

lemma encVec_injective : Function.Injective (encVec (Γ := Γ)) := by
  intro g₁ g₂ h
  by_cases h1 : g₁ = default <;> by_cases h2 : g₂ = default
  · rw [h1, h2]
  · exfalso; have h0 := congrFun h ⟨0, blockSize_pos Γ⟩; simp [encVec, h1, h2] at h0
  · exfalso; have h0 := congrFun h ⟨0, blockSize_pos Γ⟩; simp [encVec, h1, h2] at h0
  · have hj := congrFun h (Fintype.equivFin Γ g₁)
    simp only [encVec, h1, h2, ↓reduceIte, Option.some.injEq] at hj
    exact (Fintype.equivFin Γ).injective (of_decide_eq_true hj.symm)

noncomputable def decVec : (Fin (blockSize Γ) → Option Bool) → Γ := Function.invFun (encVec (Γ := Γ))
lemma decVec_encVec (g : Γ) : decVec (encVec g) = g := Function.leftInverse_invFun encVec_injective g

noncomputable def encList (g : Γ) : List (Option Bool) := List.ofFn (encVec g)
lemma encList_length (g : Γ) : (encList g).length = blockSize Γ := by simp [encList]
lemma encList_default : encList (Γ := Γ) default = List.replicate (blockSize Γ) none := by
  apply List.ext_getElem <;> simp [encList, encVec_default]
lemma encList_default_exists : ∃ n, encList (Γ := Γ) default = List.replicate n (default : Option Bool) :=
  ⟨blockSize Γ, encList_default⟩
lemma encList_rev_default_exists : ∃ n, (encList (Γ := Γ) default).reverse = List.replicate n (default : Option Bool) :=
  ⟨blockSize Γ, by rw [encList_default, List.reverse_replicate]; rfl⟩
lemma encList_allSome {g : Γ} (hg : g ≠ default) : ∀ x ∈ encList g, x.isSome = true := by
  intro x hx; simp only [encList, List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩; exact encVec_isSome hg j

noncomputable def trTape' (L R : ListBlank Γ) : Tape (Option Bool) :=
  Tape.mk' (L.flatMap (fun g => (encList g).reverse) encList_rev_default_exists)
    (R.flatMap encList encList_default_exists)

noncomputable def trTape (T : Tape Γ) : Tape (Option Bool) := trTape' T.left T.right₀
lemma trTape_mk' (L R : ListBlank Γ) : trTape (Tape.mk' L R) = trTape' L R := by simp [trTape]

lemma trTape'_move_left (L R : ListBlank Γ) :
    (Tape.move Dir.left)^[blockSize Γ] (trTape' L R) = trTape' L.tail (R.cons L.head) := by
  obtain ⟨a, L, rfl⟩ := L.exists_cons
  simp only [trTape', ListBlank.cons_flatMap, ListBlank.head_cons, ListBlank.tail_cons]
  suffices ∀ {L' R' : ListBlank (Option Bool)} {l₁ l₂ : List (Option Bool)},
      encList a = List.reverseAux l₁ l₂ →
      (Tape.move Dir.left)^[l₁.length] (Tape.mk' (ListBlank.append l₁ L') (ListBlank.append l₂ R')) =
        Tape.mk' L' (ListBlank.append (encList a) R') by
    simpa [encList_length] using this (l₁ := (encList a).reverse) (l₂ := []) (by simp)
  intro L' R' l₁ l₂ e; induction l₁ generalizing l₂ with
  | nil => cases e; rfl
  | cons b l₁ ih =>
    simp only [List.length, Function.iterate_succ_apply]; convert ih e
    simp only [ListBlank.tail_cons, ListBlank.append, Tape.move_left_mk', ListBlank.head_cons]

lemma trTape'_move_right (L R : ListBlank Γ) :
    (Tape.move Dir.right)^[blockSize Γ] (trTape' L R) = trTape' (L.cons R.head) R.tail := by
  suffices ∀ i (T : Tape (Option Bool)), (Tape.move Dir.right)^[i] ((Tape.move Dir.left)^[i] T) = T by
    refine (Eq.symm ?_).trans (this (blockSize Γ) _)
    simp only [trTape'_move_left, ListBlank.cons_head_tail, ListBlank.head_cons, ListBlank.tail_cons]
  intro i T; induction i with | zero => rfl | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', Tape.move_left_right, ih]

lemma trTape_move (T : Tape Γ) (d : Dir) : (Tape.move d)^[blockSize Γ] (trTape T) = trTape (T.move d) := by
  obtain ⟨L, R, rfl⟩ := T.exists_mk'; cases d <;> simp [trTape_mk', trTape'_move_left, trTape'_move_right]

inductive CState (Γ Λ : Type) [Fintype Γ] where
  | expLoop | expAfterErase (a : Bool) | expCheckLast (a : Bool) | expSkipRem (a : Bool)
  | expSkipAcc (isLast a : Bool) | expWrite (isLast a : Bool) (i : Fin (blockSize Γ))
  | expWriteMove (isLast a : Bool) (i : Fin (blockSize Γ)) | expBackInit (isLast : Bool)
  | expBackAcc (isLast : Bool) | expBackRemInit | expBackRem
  | simRead (q : Λ) (i : Fin (blockSize Γ + 1)) (v : Fin (blockSize Γ) → Option Bool)
  | simReadBack (q : Λ) (k : Fin (blockSize Γ + 1)) (v : Fin (blockSize Γ) → Option Bool)
  | simMove (q : Λ) (d : Dir) (k : Fin (blockSize Γ + 1))
  | simWrite (q : Λ) (g : Γ) (i : Fin (blockSize Γ))
  | simWriteMove (q : Λ) (g : Γ) (i : Fin (blockSize Γ))
  | simWriteBack (q : Λ) (k : Fin (blockSize Γ + 1))
  | cmpLoop | cmpReadWrite (i : Fin (blockSize Γ)) (v : Fin (blockSize Γ) → Option Bool)
  | cmpReadMove (i : Fin (blockSize Γ)) (v : Fin (blockSize Γ) → Option Bool)
  | cmpCheckLast (b : Bool) | cmpSkipRem (b : Bool) | cmpSkipAcc (isLast b : Bool)
  | cmpWriteBit (isLast b : Bool) | cmpBackInit (isLast : Bool) | cmpBackAcc (isLast : Bool)
  | cmpBackRemInit | cmpBackRem | halt

instance : Inhabited (CState Γ Λ) := ⟨.expLoop⟩
@[simp] lemma cState_default_eq {Γ Λ : Type} [Fintype Γ] : (default : CState Γ Λ) = .expLoop := rfl

noncomputable instance instFintypeCState [Fintype Λ] : Fintype (CState Γ Λ) := by
  classical
  let b := blockSize Γ; let V := Fin b → Option Bool
  haveI : Fintype Dir := Fintype.ofEquiv Bool
    ⟨fun x => if x then .right else .left, fun d => match d with | .left => false | .right => true,
     fun x => by cases x <;> rfl, fun d => by cases d <;> rfl⟩
  let T := Fin 29 × Option Λ × Option Γ × Option Dir × Option Bool × Option Bool ×
    Option (Fin b) × Option (Fin (b + 1)) × Option V
  let n := @Option.none
  let toT : CState Γ Λ → T
    | .expLoop => (0,n,n,n,n,n,n,n,n) | .expAfterErase a => (1,n,n,n,some a,n,n,n,n)
    | .expCheckLast a => (2,n,n,n,some a,n,n,n,n) | .expSkipRem a => (3,n,n,n,some a,n,n,n,n)
    | .expSkipAcc l a => (4,n,n,n,some l,some a,n,n,n) | .expWrite l a i => (5,n,n,n,some l,some a,some i,n,n)
    | .expWriteMove l a i => (6,n,n,n,some l,some a,some i,n,n) | .expBackInit l => (7,n,n,n,some l,n,n,n,n)
    | .expBackAcc l => (8,n,n,n,some l,n,n,n,n) | .expBackRemInit => (9,n,n,n,n,n,n,n,n)
    | .expBackRem => (10,n,n,n,n,n,n,n,n) | .simRead q i v => (11,some q,n,n,n,n,n,some i,some v)
    | .simReadBack q k v => (12,some q,n,n,n,n,n,some k,some v) | .simMove q d k => (13,some q,n,some d,n,n,n,some k,n)
    | .simWrite q g i => (14,some q,some g,n,n,n,some i,n,n) | .simWriteMove q g i => (15,some q,some g,n,n,n,some i,n,n)
    | .simWriteBack q k => (16,some q,n,n,n,n,n,some k,n) | .cmpLoop => (17,n,n,n,n,n,n,n,n)
    | .cmpReadWrite i v => (18,n,n,n,n,n,some i,n,some v) | .cmpReadMove i v => (19,n,n,n,n,n,some i,n,some v)
    | .cmpCheckLast c => (20,n,n,n,some c,n,n,n,n) | .cmpSkipRem c => (21,n,n,n,some c,n,n,n,n)
    | .cmpSkipAcc l c => (22,n,n,n,some l,some c,n,n,n) | .cmpWriteBit l c => (23,n,n,n,some l,some c,n,n,n)
    | .cmpBackInit l => (24,n,n,n,some l,n,n,n,n) | .cmpBackAcc l => (25,n,n,n,some l,n,n,n,n)
    | .cmpBackRemInit => (26,n,n,n,n,n,n,n,n) | .cmpBackRem => (27,n,n,n,n,n,n,n,n) | .halt => (28,n,n,n,n,n,n,n,n)
  let fromT : T → Option (CState Γ Λ)
    | (0,_,_,_,_,_,_,_,_) => some .expLoop | (1,_,_,_,some a,_,_,_,_) => some (.expAfterErase a)
    | (2,_,_,_,some a,_,_,_,_) => some (.expCheckLast a) | (3,_,_,_,some a,_,_,_,_) => some (.expSkipRem a)
    | (4,_,_,_,some l,some a,_,_,_) => some (.expSkipAcc l a) | (5,_,_,_,some l,some a,some i,_,_) => some (.expWrite l a i)
    | (6,_,_,_,some l,some a,some i,_,_) => some (.expWriteMove l a i) | (7,_,_,_,some l,_,_,_,_) => some (.expBackInit l)
    | (8,_,_,_,some l,_,_,_,_) => some (.expBackAcc l) | (9,_,_,_,_,_,_,_,_) => some .expBackRemInit
    | (10,_,_,_,_,_,_,_,_) => some .expBackRem | (11,some q,_,_,_,_,_,some i,some v) => some (.simRead q i v)
    | (12,some q,_,_,_,_,_,some k,some v) => some (.simReadBack q k v) | (13,some q,_,some d,_,_,_,some k,_) => some (.simMove q d k)
    | (14,some q,some g,_,_,_,some i,_,_) => some (.simWrite q g i) | (15,some q,some g,_,_,_,some i,_,_) => some (.simWriteMove q g i)
    | (16,some q,_,_,_,_,_,some k,_) => some (.simWriteBack q k) | (17,_,_,_,_,_,_,_,_) => some .cmpLoop
    | (18,_,_,_,_,_,some i,_,some v) => some (.cmpReadWrite i v) | (19,_,_,_,_,_,some i,_,some v) => some (.cmpReadMove i v)
    | (20,_,_,_,some c,_,_,_,_) => some (.cmpCheckLast c) | (21,_,_,_,some c,_,_,_,_) => some (.cmpSkipRem c)
    | (22,_,_,_,some l,some c,_,_,_) => some (.cmpSkipAcc l c) | (23,_,_,_,some l,some c,_,_,_) => some (.cmpWriteBit l c)
    | (24,_,_,_,some l,_,_,_,_) => some (.cmpBackInit l) | (25,_,_,_,some l,_,_,_,_) => some (.cmpBackAcc l)
    | (26,_,_,_,_,_,_,_,_) => some .cmpBackRemInit | (27,_,_,_,_,_,_,_,_) => some .cmpBackRem
    | (28,_,_,_,_,_,_,_,_) => some .halt | _ => none
  have hleft : ∀ s : CState Γ Λ, fromT (toT s) = some s := fun s => by cases s <;> rfl
  exact Fintype.ofInjective toT fun x y h => Option.some.inj (by rw [← hleft x, ← hleft y, h])

noncomputable def compiledMachine (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) :
    TM0.Machine (Option Bool) (CState Γ Λ) :=
  let b := blockSize Γ; let hb : 0 < b := blockSize_pos Γ
  fun q a => match q with
  | .expLoop => match a with
    | none => some (.simRead default 0 (fun _ => none), .write none)
    | some bit => some (.expAfterErase bit, .write none)
  | .expAfterErase bit => some (.expCheckLast bit, .move .right)
  | .expCheckLast bit => match a with
    | some _ => some (.expSkipRem bit, .move .right)
    | none => some (.expSkipAcc true bit, .move .right)
  | .expSkipRem bit => match a with
    | some _ => some (.expSkipRem bit, .move .right)
    | none => some (.expSkipAcc false bit, .move .right)
  | .expSkipAcc isLast bit => match a with
    | some _ => some (.expSkipAcc isLast bit, .move .right)
    | none => some (.expWrite isLast bit ⟨0, hb⟩, .write none)
  | .expWrite isLast bit i => some (.expWriteMove isLast bit i, .write (encVec (spec.embed bit) i))
  | .expWriteMove isLast bit i =>
    if h : i.val + 1 < b then some (.expWrite isLast bit ⟨i.val + 1, h⟩, .move .right)
    else some (.expBackInit isLast, .move .right)
  | .expBackInit isLast => some (.expBackAcc isLast, .move .left)
  | .expBackAcc isLast => match a with
    | some _ => some (.expBackAcc isLast, .move .left)
    | none => if isLast then some (.simRead default 0 (fun _ => none), .move .right)
              else some (.expBackRemInit, .move .left)
  | .expBackRemInit => some (.expBackRem, .write a)
  | .expBackRem => match a with
    | some _ => some (.expBackRem, .move .left)
    | none => some (.expLoop, .move .right)
  | .simRead s i v =>
    if h : i.val < b then
      some (.simRead s ⟨i.val + 1, Nat.succ_lt_succ h⟩ (Function.update v ⟨i.val, h⟩ a), .move .right)
    else some (.simReadBack s ⟨b, Nat.lt_succ_self b⟩ v, .write a)
  | .simReadBack s k v => match hk : k.val with
    | 0 => match M s (decVec v) with
      | none => some (.cmpLoop, .write a)
      | some (s', .move d) => some (.simMove s' d ⟨b, Nat.lt_succ_self b⟩, .write a)
      | some (s', .write g') => some (.simWrite s' g' ⟨0, hb⟩, .write a)
    | k' + 1 => some (.simReadBack s ⟨k', by have := k.isLt; omega⟩ v, .move .left)
  | .simMove s d k => match hk : k.val with
    | 0 => some (.simRead s 0 (fun _ => none), .write a)
    | k' + 1 => some (.simMove s d ⟨k', by have := k.isLt; omega⟩, .move d)
  | .simWrite s g i => some (.simWriteMove s g i, .write (encVec g i))
  | .simWriteMove s g i =>
    if h : i.val + 1 < b then some (.simWrite s g ⟨i.val + 1, h⟩, .move .right)
    else some (.simWriteBack s ⟨b, Nat.lt_succ_self b⟩, .move .right)
  | .simWriteBack s k => match hk : k.val with
    | 0 => some (.simRead s 0 (fun _ => none), .write a)
    | k' + 1 => some (.simWriteBack s ⟨k', by have := k.isLt; omega⟩, .move .left)
  | .cmpLoop => match a with
    | none => some (.halt, .write none)
    | some _ => some (.cmpReadWrite ⟨0, hb⟩ (fun _ => none), .write a)
  | .cmpReadWrite i v => some (.cmpReadMove i (Function.update v i a), .write none)
  | .cmpReadMove i v =>
    if h : i.val + 1 < b then some (.cmpReadWrite ⟨i.val + 1, h⟩ v, .move .right)
    else some (.cmpCheckLast (decide (decVec v = spec.embed true)), .move .right)
  | .cmpCheckLast bit => match a with
    | some _ => some (.cmpSkipRem bit, .move .right)
    | none => some (.cmpSkipAcc true bit, .move .right)
  | .cmpSkipRem bit => match a with
    | some _ => some (.cmpSkipRem bit, .move .right)
    | none => some (.cmpSkipAcc false bit, .move .right)
  | .cmpSkipAcc isLast bit => match a with
    | some _ => some (.cmpSkipAcc isLast bit, .move .right)
    | none => some (.cmpWriteBit isLast bit, .write none)
  | .cmpWriteBit isLast bit => some (.cmpBackInit isLast, .write (some bit))
  | .cmpBackInit isLast => some (.cmpBackAcc isLast, .move .left)
  | .cmpBackAcc isLast => match a with
    | some _ => some (.cmpBackAcc isLast, .move .left)
    | none => if isLast then some (.halt, .move .right) else some (.cmpBackRemInit, .move .left)
  | .cmpBackRemInit => some (.cmpBackRem, .write a)
  | .cmpBackRem => match a with
    | some _ => some (.cmpBackRem, .move .left)
    | none => some (.cmpLoop, .move .right)
  | .halt => none

private lemma simMove_reaches (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) (s : Λ) (d : Dir) :
    ∀ k (hk : k ≤ blockSize Γ) (T : Tape (Option Bool)),
      (tick (compiledMachine spec M))^[k + 1] (some ⟨.simMove s d ⟨k, Nat.lt_succ_of_le hk⟩, T⟩) =
        some ⟨.simRead s 0 (fun _ => none), (Tape.move d)^[k] T⟩
  | 0, _, T => by simp [tick, TM0.step, compiledMachine]
  | k + 1, hk, T => by
    rw [Function.iterate_succ_apply]
    have h1 : tick (compiledMachine spec M) (some ⟨.simMove s d ⟨k + 1, Nat.lt_succ_of_le hk⟩, T⟩) =
        some ⟨.simMove s d ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩, T.move d⟩ := by
      simp [tick, TM0.step, compiledMachine]
    rw [h1, simMove_reaches spec M s d k (Nat.le_of_succ_le hk) (T.move d), ← Function.iterate_succ_apply]

private lemma simWriteBack_reaches (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) (s : Λ) :
    ∀ k (hk : k ≤ blockSize Γ) (T : Tape (Option Bool)),
      (tick (compiledMachine spec M))^[k + 1] (some ⟨.simWriteBack s ⟨k, Nat.lt_succ_of_le hk⟩, T⟩) =
        some ⟨.simRead s 0 (fun _ => none), (Tape.move .left)^[k] T⟩
  | 0, _, T => by simp [tick, TM0.step, compiledMachine]
  | k + 1, hk, T => by
    rw [Function.iterate_succ_apply]
    have h1 : tick (compiledMachine spec M) (some ⟨.simWriteBack s ⟨k + 1, Nat.lt_succ_of_le hk⟩, T⟩) =
        some ⟨.simWriteBack s ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩, T.move .left⟩ := by
      simp [tick, TM0.step, compiledMachine]
    rw [h1, simWriteBack_reaches spec M s k (Nat.le_of_succ_le hk) (T.move .left), ← Function.iterate_succ_apply]

private lemma simReadBack_reaches (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) (s : Λ)
    (v : Fin (blockSize Γ) → Option Bool) :
    ∀ k (hk : k ≤ blockSize Γ) (T : Tape (Option Bool)),
      (tick (compiledMachine spec M))^[k] (some ⟨.simReadBack s ⟨k, Nat.lt_succ_of_le hk⟩ v, T⟩) =
        some ⟨.simReadBack s ⟨0, Nat.succ_pos _⟩ v, (Tape.move .left)^[k] T⟩
  | 0, _, _ => rfl
  | k + 1, hk, T => by
    rw [Function.iterate_succ_apply]
    have h1 : tick (compiledMachine spec M) (some ⟨.simReadBack s ⟨k + 1, Nat.lt_succ_of_le hk⟩ v, T⟩) =
        some ⟨.simReadBack s ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ v, T.move .left⟩ := by
      simp [tick, TM0.step, compiledMachine]
    rw [h1, simReadBack_reaches spec M s v k (Nat.le_of_succ_le hk) (T.move .left), ← Function.iterate_succ_apply]

private lemma simRead_reaches (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) (s : Λ) (L R : ListBlank Γ) :
    ∀ r (hr : r ≤ blockSize Γ) (v : Fin (blockSize Γ) → Option Bool),
      (∀ j : Fin (blockSize Γ), j.val < blockSize Γ - r → v j = encVec R.head j) →
      (tick (compiledMachine spec M))^[r + 1]
        (some ⟨.simRead s ⟨blockSize Γ - r, by omega⟩ v, (Tape.move .right)^[blockSize Γ - r] (trTape' L R)⟩) =
        some ⟨.simReadBack s ⟨blockSize Γ, Nat.lt_succ_self _⟩ (encVec R.head),
          (Tape.move .right)^[blockSize Γ] (trTape' L R)⟩
  | 0, _, v, hv => by
    have : v = encVec R.head := funext fun j => hv j (by omega); subst this
    simp only [Nat.sub_zero, Nat.zero_add, Function.iterate_one, tick, Option.bind_some, TM0.step,
      compiledMachine, lt_self_iff_false, ↓reduceDIte, Option.map_some, Tape.write_self]
  | r + 1, hr, v, hv => by
    let i := blockSize Γ - (r + 1); have hi : i < blockSize Γ := by omega
    have hi1 : i + 1 = blockSize Γ - r := by omega
    have hhead : ((Tape.move .right)^[i] (trTape' L R)).head = encVec R.head ⟨i, hi⟩ := by
      rw [Tape.move_right_n_head]; obtain ⟨a, R', rfl⟩ := R.exists_cons
      simp only [trTape', Tape.mk'_nth_nat, ListBlank.cons_flatMap, ListBlank.head_cons]
      have hnth : (ListBlank.append (encList a) (R'.flatMap encList encList_default_exists)).nth i =
          (encList a)[i]'(by rw [encList_length]; exact hi) := by
        induction R' using ListBlank.induction_on with | _ l =>
        simp only [ListBlank.flatMap_mk, ListBlank.append_mk, ListBlank.nth_mk]
        rw [List.getI_eq_getElem _ (by simp [encList_length]; omega), List.getElem_append_left (by rw [encList_length]; exact hi)]
      rw [hnth]; simp [encList]
    rw [Function.iterate_succ_apply]
    have h1 : tick (compiledMachine spec M)
        (some ⟨.simRead s ⟨i, by omega⟩ v, (Tape.move .right)^[i] (trTape' L R)⟩) =
        some ⟨.simRead s ⟨i + 1, Nat.succ_lt_succ hi⟩ (Function.update v ⟨i, hi⟩ (encVec R.head ⟨i, hi⟩)),
          (Tape.move .right)^[i + 1] (trTape' L R)⟩ := by
      simp only [tick, Option.bind_some, TM0.step, compiledMachine, hi, ↓reduceDIte, hhead, Option.map_some]
      congr 2; rw [Function.iterate_succ_apply']
    change (tick (compiledMachine spec M))^[r + 1]
      (tick (compiledMachine spec M) (some ⟨.simRead s ⟨i, by omega⟩ v, (Tape.move .right)^[i] (trTape' L R)⟩)) = _
    rw [h1]
    have hv' : ∀ j : Fin (blockSize Γ), j.val < blockSize Γ - r →
        Function.update v ⟨i, hi⟩ (encVec R.head ⟨i, hi⟩) j = encVec R.head j := by
      intro j hj; by_cases hji : j = ⟨i, hi⟩
      · subst hji; simp
      · rw [Function.update_of_ne hji]; exact hv j (by have : j.val ≠ i := fun h => hji (Fin.ext h); omega)
    simpa only [hi1] using simRead_reaches spec M s L R r (Nat.le_of_succ_le hr) _ hv'

private lemma simWrite_reaches (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) (s : Λ) (g : Γ) :
    ∀ r (hr : 0 < r) (hrle : r ≤ blockSize Γ) (L' R' : ListBlank (Option Bool)) (l₁ l₂ : List (Option Bool)),
      l₂.length = r →
      (tick (compiledMachine spec M))^[2 * r]
        (some ⟨.simWrite s g ⟨blockSize Γ - r, by omega⟩, Tape.mk' (ListBlank.append l₁ L') (ListBlank.append l₂ R')⟩) =
        some ⟨.simWriteBack s ⟨blockSize Γ, Nat.lt_succ_self _⟩,
          Tape.mk' (ListBlank.append (List.reverseAux (List.ofFn (fun j : Fin r => encVec g ⟨blockSize Γ - r + j.val, by omega⟩)) l₁) L') R'⟩
  | 0, h0, _, _, _, _, _, _ => by omega
  | r + 1, _, hrle, L', R', l₁, l₂, hl₂ => by
    rcases l₂ with _ | ⟨x, l₂'⟩; · simp at hl₂
    simp only [List.length_cons, Nat.succ.injEq] at hl₂
    let i := blockSize Γ - (r + 1); have hi : i < blockSize Γ := by omega
    have hstep1 : tick (compiledMachine spec M)
        (some ⟨.simWrite s g ⟨i, hi⟩, Tape.mk' (ListBlank.append l₁ L') (ListBlank.append (x :: l₂') R')⟩) =
        some ⟨.simWriteMove s g ⟨i, hi⟩, Tape.mk' (ListBlank.append l₁ L') (ListBlank.append (encVec g ⟨i, hi⟩ :: l₂') R')⟩ := by
      simp [tick, TM0.step, compiledMachine, ListBlank.append]
    cases r with
    | zero =>
      have hl₂' := List.eq_nil_of_length_eq_zero hl₂; subst hl₂'
      have hnot : ¬ (i + 1 < blockSize Γ) := by omega
      have hstep2 : tick (compiledMachine spec M)
          (some ⟨.simWriteMove s g ⟨i, hi⟩, Tape.mk' (ListBlank.append l₁ L') (ListBlank.append [encVec g ⟨i, hi⟩] R')⟩) =
          some ⟨.simWriteBack s ⟨blockSize Γ, Nat.lt_succ_self _⟩, Tape.mk' (ListBlank.append (encVec g ⟨i, hi⟩ :: l₁) L') R'⟩ := by
        simp [tick, TM0.step, compiledMachine, hnot, ListBlank.append]
      change (tick (compiledMachine spec M))^[2] _ = _
      rw [Function.iterate_succ_apply, hstep1, Function.iterate_one, hstep2]; simp [List.ofFn_succ, i]
    | succ r' =>
      have hlt : i + 1 < blockSize Γ := by omega
      have hstep2 : tick (compiledMachine spec M)
          (some ⟨.simWriteMove s g ⟨i, hi⟩, Tape.mk' (ListBlank.append l₁ L') (ListBlank.append (encVec g ⟨i, hi⟩ :: l₂') R')⟩) =
          some ⟨.simWrite s g ⟨i + 1, hlt⟩, Tape.mk' (ListBlank.append (encVec g ⟨i, hi⟩ :: l₁) L') (ListBlank.append l₂' R')⟩ := by
        simp [tick, TM0.step, compiledMachine, hlt, ListBlank.append]
      rw [show 2 * (r' + 1 + 1) = 2 * (r' + 1) + 1 + 1 by omega,
        Function.iterate_succ_apply, hstep1, Function.iterate_succ_apply, hstep2]
      rw [show (⟨i + 1, hlt⟩ : Fin (blockSize Γ)) = ⟨blockSize Γ - (r' + 1), by omega⟩ from Fin.ext (by dsimp only [i]; omega),
        simWrite_reaches spec M s g (r' + 1) (Nat.succ_pos r') (by omega) L' R' (encVec g ⟨i, hi⟩ :: l₁) l₂' hl₂]
      congr 4; conv_rhs => rw [List.ofFn_succ, List.reverseAux]
      congr 1; apply List.ofFn_inj.mpr; funext j; congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega

private lemma simWrite_full (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) (s : Λ) (g : Γ) (T : Tape Γ) :
    (tick (compiledMachine spec M))^[3 * blockSize Γ + 1]
      (some ⟨.simWrite s g ⟨0, blockSize_pos Γ⟩, trTape T⟩) =
      some ⟨.simRead s 0 (fun _ => none), trTape (T.write g)⟩ := by
  obtain ⟨L, R, rfl⟩ := T.exists_mk'; obtain ⟨a, R', rfl⟩ := R.exists_cons
  have hb := blockSize_pos Γ
  have hw := simWrite_reaches spec M s g (blockSize Γ) hb le_rfl
    (L.flatMap (fun x => (encList x).reverse) encList_rev_default_exists)
    (R'.flatMap encList encList_default_exists) [] (encList a) (encList_length a)
  have hof : List.ofFn (fun j : Fin (blockSize Γ) => encVec g ⟨blockSize Γ - blockSize Γ + j.val, by omega⟩) = encList g := by
    apply List.ofFn_inj.mpr; funext j; congr 1; apply Fin.ext; simp
  rw [show 3 * blockSize Γ + 1 = (blockSize Γ + 1) + 2 * blockSize Γ by omega, Function.iterate_add_apply]
  have htr : trTape (Tape.mk' L (R'.cons a)) =
      Tape.mk' (ListBlank.append [] (L.flatMap (fun x => (encList x).reverse) encList_rev_default_exists))
        (ListBlank.append (encList a) (R'.flatMap encList encList_default_exists)) := by
    simp [trTape, trTape', ListBlank.cons_flatMap, ListBlank.append]
  rw [htr, show (⟨0, hb⟩ : Fin (blockSize Γ)) = ⟨blockSize Γ - blockSize Γ, by omega⟩ from Fin.ext (by simp),
    hw, hof, show (encList g).reverseAux [] = (encList g).reverse from rfl]
  rw [show Tape.mk' (ListBlank.append (encList g).reverse (L.flatMap (fun x => (encList x).reverse) encList_rev_default_exists))
      (R'.flatMap encList encList_default_exists) = trTape' (L.cons g) R' by simp [trTape', ListBlank.cons_flatMap],
    simWriteBack_reaches spec M s (blockSize Γ) le_rfl, trTape'_move_left]
  simp [trTape, Tape.write_mk']

private lemma simRead_roundtrip (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) (q : Λ) (L R : ListBlank Γ) :
    ReachesIn (compiledMachine spec M) ⟨.simRead q 0 (fun _ => none), trTape' L R⟩
      ⟨.simReadBack q ⟨0, Nat.succ_pos _⟩ (encVec R.head), trTape' L R⟩ (2 * blockSize Γ + 1) := by
  refine ⟨blockSize Γ + (blockSize Γ + 1), by omega, ?_⟩; rw [Function.iterate_add_apply]
  have hr := simRead_reaches spec M q L R (blockSize Γ) le_rfl (fun _ => none) (by intro j hj; omega)
  rw [show (0 : Fin (blockSize Γ + 1)) = ⟨blockSize Γ - blockSize Γ, by omega⟩ from Fin.ext (by simp),
    ← show (Tape.move .right)^[blockSize Γ - blockSize Γ] (trTape' L R) = trTape' L R by simp,
    hr, simReadBack_reaches spec M q (encVec R.head) (blockSize Γ) le_rfl, trTape'_move_right, trTape'_move_left]
  simp

private lemma sim_one_step (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) (c₁ c₂ : TM0.Cfg Γ Λ)
    (h : TM0.step M c₁ = some c₂) :
    ReachesIn (compiledMachine spec M) ⟨.simRead c₁.q 0 (fun _ => none), trTape c₁.Tape⟩
      ⟨.simRead c₂.q 0 (fun _ => none), trTape c₂.Tape⟩ (5 * blockSize Γ + 3) := by
  rcases c₁ with ⟨q₁, T₁⟩; obtain ⟨L, R, rfl⟩ := T₁.exists_mk'
  simp only [TM0.step, Tape.mk'_head, Option.map_eq_some_iff] at h; rcases h with ⟨⟨q₂, act⟩, hM, rfl⟩
  rw [trTape_mk']
  refine rtrans (by omega) (simRead_roundtrip spec M q₁ L R) ?_
  cases act with
  | move d =>
    refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, decVec_encVec, hM, Option.map_some, Tape.write_self]; subst hM₀
    refine ⟨blockSize Γ + 1, by omega, ?_⟩
    rw [simMove_reaches spec M q₂ d (blockSize Γ) le_rfl, ← trTape_mk', trTape_move]
  | write g' =>
    refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, decVec_encVec, hM, Option.map_some, Tape.write_self]; subst hM₀
    refine ⟨3 * blockSize Γ + 1, by omega, ?_⟩
    rw [← trTape_mk']; exact simWrite_full spec M q₂ g' _

private lemma sim_iter (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) :
    ∀ k (c₁ c₂ : TM0.Cfg Γ Λ), (tick M)^[k] (some c₁) = some c₂ →
      ReachesIn (compiledMachine spec M) ⟨.simRead c₁.q 0 (fun _ => none), trTape c₁.Tape⟩
        ⟨.simRead c₂.q 0 (fun _ => none), trTape c₂.Tape⟩ (k * (5 * blockSize Γ + 3))
  | 0, c₁, c₂, he => by simp only [Function.iterate_zero_apply, Option.some.injEq] at he; subst he; simpa using ReachesIn.refl _ _
  | k + 1, c₁, c₂, he => by
    rw [Function.iterate_succ_apply] at he
    cases hs : TM0.step M c₁ with
    | none => simp only [tick, Option.bind_some, hs] at he; rw [tick_none_iter] at he; cases he
    | some mid =>
      simp only [tick, Option.bind_some, hs] at he
      exact ((sim_one_step spec M c₁ mid hs).trans (sim_iter spec M k mid c₂ he)).mono (Nat.le_of_eq (by ring))

private lemma sim_halt (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) (z : TM0.Cfg Γ Λ)
    (hhalt : TM0.step M z = none) :
    ReachesIn (compiledMachine spec M) ⟨.simRead z.q 0 (fun _ => none), trTape z.Tape⟩
      ⟨.cmpLoop, trTape z.Tape⟩ (2 * blockSize Γ + 2) := by
  rcases z with ⟨q, T⟩; obtain ⟨L, R, rfl⟩ := T.exists_mk'
  simp only [TM0.step, Tape.mk'_head, Option.map_eq_none_iff] at hhalt; rw [trTape_mk']
  refine rtrans (by omega) (simRead_roundtrip spec M q L R) ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, decVec_encVec, hhalt, Option.map_some, Tape.write_self]; subst hM₀
  exact (ReachesIn.refl _ _).mono (by omega)

private lemma expWrite_reaches (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) (isLast a : Bool) :
    ∀ r (hr : 0 < r) (hrle : r ≤ blockSize Γ) (L' : ListBlank (Option Bool)) (l₁ : List (Option Bool)),
      (tick (compiledMachine spec M))^[2 * r]
        (some ⟨.expWrite isLast a ⟨blockSize Γ - r, by omega⟩, Tape.mk' (ListBlank.append l₁ L') (ListBlank.mk [])⟩) =
        some ⟨.expBackInit isLast,
          Tape.mk' (ListBlank.append (List.reverseAux (List.ofFn (fun j : Fin r => encVec (spec.embed a) ⟨blockSize Γ - r + j.val, by omega⟩)) l₁) L') (ListBlank.mk [])⟩
  | 0, h0, _, _, _ => by omega
  | r + 1, _, hrle, L', l₁ => by
    let i := blockSize Γ - (r + 1); have hi : i < blockSize Γ := by omega
    have hstep1 : tick (compiledMachine spec M)
        (some ⟨.expWrite isLast a ⟨i, hi⟩, Tape.mk' (ListBlank.append l₁ L') (ListBlank.mk [])⟩) =
        some ⟨.expWriteMove isLast a ⟨i, hi⟩, Tape.mk' (ListBlank.append l₁ L') (ListBlank.mk [encVec (spec.embed a) ⟨i, hi⟩])⟩ := by
      simp [tick, TM0.step, compiledMachine]
    cases r with
    | zero =>
      have hnot : ¬ (i + 1 < blockSize Γ) := by omega
      have hstep2 : tick (compiledMachine spec M)
          (some ⟨.expWriteMove isLast a ⟨i, hi⟩, Tape.mk' (ListBlank.append l₁ L') (ListBlank.mk [encVec (spec.embed a) ⟨i, hi⟩])⟩) =
          some ⟨.expBackInit isLast, Tape.mk' (ListBlank.append (encVec (spec.embed a) ⟨i, hi⟩ :: l₁) L') (ListBlank.mk [])⟩ := by
        simp [tick, TM0.step, compiledMachine, hnot, ListBlank.append]
      change (tick (compiledMachine spec M))^[2] _ = _
      rw [Function.iterate_succ_apply, hstep1, Function.iterate_one, hstep2]; simp [List.ofFn_succ, i]
    | succ r' =>
      have hlt : i + 1 < blockSize Γ := by omega
      have hstep2 : tick (compiledMachine spec M)
          (some ⟨.expWriteMove isLast a ⟨i, hi⟩, Tape.mk' (ListBlank.append l₁ L') (ListBlank.mk [encVec (spec.embed a) ⟨i, hi⟩])⟩) =
          some ⟨.expWrite isLast a ⟨i + 1, hlt⟩, Tape.mk' (ListBlank.append (encVec (spec.embed a) ⟨i, hi⟩ :: l₁) L') (ListBlank.mk [])⟩ := by
        simp [tick, TM0.step, compiledMachine, hlt, ListBlank.append]
      rw [show 2 * (r' + 1 + 1) = 2 * (r' + 1) + 1 + 1 by omega,
        Function.iterate_succ_apply, hstep1, Function.iterate_succ_apply, hstep2]
      rw [show (⟨i + 1, hlt⟩ : Fin (blockSize Γ)) = ⟨blockSize Γ - (r' + 1), by omega⟩ from Fin.ext (by dsimp only [i]; omega),
        expWrite_reaches spec M isLast a (r' + 1) (Nat.succ_pos r') (by omega) L' (encVec (spec.embed a) ⟨i, hi⟩ :: l₁)]
      congr 4; conv_rhs => rw [List.ofFn_succ, List.reverseAux]
      congr 1; apply List.ofFn_inj.mpr; funext j; congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega

private lemma expWrite_full (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) (isLast a : Bool) (L' : ListBlank (Option Bool)) :
    (tick (compiledMachine spec M))^[2 * blockSize Γ]
      (some ⟨.expWrite isLast a ⟨0, blockSize_pos Γ⟩, Tape.mk' L' (ListBlank.mk [])⟩) =
      some ⟨.expBackInit isLast, Tape.mk' (ListBlank.append (encList (spec.embed a)).reverse L') (ListBlank.mk [])⟩ := by
  have hb := blockSize_pos Γ
  have hw := expWrite_reaches spec M isLast a (blockSize Γ) hb le_rfl L' []
  have hof : List.ofFn (fun j : Fin (blockSize Γ) => encVec (spec.embed a) ⟨blockSize Γ - blockSize Γ + j.val, by omega⟩) =
      encList (spec.embed a) := by apply List.ofFn_inj.mpr; funext j; congr 1; apply Fin.ext; simp
  rw [show (⟨0, hb⟩ : Fin (blockSize Γ)) = ⟨blockSize Γ - blockSize Γ, by omega⟩ from Fin.ext (by simp)]
  simpa only [ListBlank.append, hof, show (encList (spec.embed a)).reverseAux [] = (encList (spec.embed a)).reverse from rfl] using hw

private lemma expand_step_last (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ)
    (a : Bool) (acc : List (Option Bool)) (hacc : ∀ x ∈ acc, x.isSome = true) :
    ReachesIn (compiledMachine spec M)
      ⟨.expLoop, Tape.mk' (ListBlank.mk []) (ListBlank.mk ([some a] ++ [none] ++ acc))⟩
      ⟨.simRead default 0 (fun _ => none), Tape.mk' (ListBlank.mk []) (ListBlank.mk (acc ++ encList (spec.embed a)))⟩
      (2 * acc.length + 3 * blockSize Γ + 8) := by
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, List.singleton_append, Tape.mk'_head, ListBlank.head_mk, Tape.write_mk', ListBlank.tail_mk, ListBlank.cons_mk]; subst hM₀
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Tape.move_right_mk', ListBlank.head_mk, List.headI_cons, ListBlank.tail_mk, List.tail_cons, listBlank_cons_none_empty, Option.map_some]; subst hM₀
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Tape.mk'_head, ListBlank.head_mk]; subst hM₀
  refine rtrans (t₁ := acc.length) (c₂ := ⟨.expSkipAcc true a, Tape.mk' (ListBlank.append acc.reverse (ListBlank.mk [])) (ListBlank.mk [])⟩) (by omega)
    ⟨acc.length, le_rfl, by simpa [ListBlank.append_mk] using scanRight (compiledMachine spec M) (.expSkipAcc true a) Option.isSome (fun x hx => by cases x <;> simp [compiledMachine] at hx ⊢) acc hacc (ListBlank.mk []) (ListBlank.mk [])⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Tape.mk'_head, ListBlank.head_mk, List.headI_nil, option_default_eq_none, Option.map_some, Tape.write_mk', ListBlank.tail_mk, List.tail_nil, listBlank_cons_none_empty]; subst hM₀
  refine rtrans (t₁ := 2 * blockSize Γ) (by omega) ⟨2 * blockSize Γ, le_rfl, by rw [expWrite_full, ← ListBlank.append_assoc, ← List.reverse_append]⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Option.map_some]; subst hM₀
  have hall' : ∀ x ∈ acc ++ encList (spec.embed a), x.isSome = true := fun x hx =>
    (List.mem_append.mp hx).elim (hacc x) (encList_allSome (spec.embed_ne_default a) x)
  refine rtrans (t₁ := acc.length + blockSize Γ) (c₂ := ⟨.expBackAcc true, (Tape.mk' (ListBlank.mk []) (ListBlank.mk (acc ++ encList (spec.embed a)))).move .left⟩) (by omega)
    ⟨(acc ++ encList (spec.embed a)).length, by simp [encList_length], by simpa [ListBlank.append_mk] using scanLeft (compiledMachine spec M) (.expBackAcc true) Option.isSome (fun x hx => by cases x <;> simp [compiledMachine] at hx ⊢) (acc ++ encList (spec.embed a)) hall' (ListBlank.mk []) (ListBlank.mk [])⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Tape.move_left_mk', Tape.mk'_head, ListBlank.head_cons, ListBlank.head_mk, List.headI_nil, option_default_eq_none, ↓reduceIte, Option.map_some, Tape.move_right_mk', ListBlank.tail_mk, List.tail_nil, listBlank_cons_none_empty, ListBlank.tail_cons]; subst hM₀
  exact (ReachesIn.refl _ _).mono (by omega)

private lemma expand_step_cons (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ)
    (a b : Bool) (rest : Word) (acc : List (Option Bool)) (hacc : ∀ x ∈ acc, x.isSome = true) :
    ReachesIn (compiledMachine spec M)
      ⟨.expLoop, Tape.mk' (ListBlank.mk []) (ListBlank.mk ((a :: b :: rest).map some ++ [none] ++ acc))⟩
      ⟨.expLoop, Tape.mk' (ListBlank.mk []) (ListBlank.mk ((b :: rest).map some ++ [none] ++ (acc ++ encList (spec.embed a))))⟩
      (2 * rest.length + 2 * acc.length + 3 * blockSize Γ + 14) := by
  let rlist := (b :: rest).map some
  have hrall : ∀ x ∈ rlist, x.isSome = true := by intro x hx; simp only [rlist, List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
  let Lsep := (ListBlank.append rlist.reverse (ListBlank.mk [])).cons none
  let acc' := acc ++ encList (spec.embed a)
  have hacc' : ∀ x ∈ acc', x.isSome = true := fun x hx => (List.mem_append.mp hx).elim (hacc x) (encList_allSome (spec.embed_ne_default a) x)
  change ReachesIn (compiledMachine spec M) ⟨CState.expLoop, Tape.mk' (ListBlank.mk []) (ListBlank.mk (some a :: (some b :: (rest.map some ++ [none] ++ acc))))⟩ _ _
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Tape.mk'_head, ListBlank.head_mk, List.headI_cons, Option.map_some, Tape.write_mk', ListBlank.tail_mk, List.tail_cons, ListBlank.cons_mk]; subst hM₀
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Tape.move_right_mk', ListBlank.head_mk, List.headI_cons, ListBlank.tail_mk, List.tail_cons, listBlank_cons_none_empty, Option.map_some]; subst hM₀
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Tape.mk'_head, ListBlank.head_mk, List.headI_cons, Tape.move_right_mk', ListBlank.tail_mk, List.tail_cons, ListBlank.cons_mk, Option.map_some]; subst hM₀
  refine rtrans (t₁ := rest.length) (c₂ := ⟨.expSkipRem a, Tape.mk' (ListBlank.append rlist.reverse (ListBlank.mk [])) (ListBlank.mk (none :: acc))⟩) (by omega) ⟨(rest.map some).length, by simp, by
    simpa [rlist, ListBlank.append_mk, List.append_assoc, List.reverse_cons, listBlank_append_singleton_right] using scanRight (compiledMachine spec M) (.expSkipRem a) Option.isSome
      (fun x hx => by cases x <;> simp [compiledMachine] at hx ⊢) (rest.map some)
      (by intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl) (ListBlank.mk [some b]) (ListBlank.mk (none :: acc))⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Tape.mk'_head, ListBlank.head_mk, List.headI_cons, Tape.move_right_mk', ListBlank.tail_mk, List.tail_cons, Option.map_some]; subst hM₀
  refine rtrans (t₁ := acc.length) (c₂ := ⟨.expSkipAcc false a, Tape.mk' (ListBlank.append acc.reverse Lsep) (ListBlank.mk [])⟩) (by omega) ⟨acc.length, le_rfl, by
    simpa [Lsep, ListBlank.append_mk] using scanRight (compiledMachine spec M) (.expSkipAcc false a) Option.isSome
      (fun x hx => by cases x <;> simp [compiledMachine] at hx ⊢) acc hacc Lsep (ListBlank.mk [])⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Tape.mk'_head, ListBlank.head_mk, List.headI_nil, option_default_eq_none, Option.map_some, Tape.write_mk', ListBlank.tail_mk, List.tail_nil, listBlank_cons_none_empty]; subst hM₀
  refine rtrans (t₁ := 2 * blockSize Γ) (by omega) ⟨2 * blockSize Γ, le_rfl, by rw [expWrite_full, ← ListBlank.append_assoc, ← List.reverse_append]⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Option.map_some]; subst hM₀
  refine rtrans (t₁ := acc.length + blockSize Γ) (c₂ := ⟨.expBackAcc false, (Tape.mk' Lsep (ListBlank.mk acc')).move .left⟩) (by omega) ⟨acc'.length, by simp [acc', encList_length], by
    simpa [acc', Lsep, ListBlank.append_mk] using scanLeft (compiledMachine spec M) (.expBackAcc false) Option.isSome
      (fun x hx => by cases x <;> simp [compiledMachine] at hx ⊢) acc' hacc' Lsep (ListBlank.mk [])⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Lsep, Tape.move_left_mk', Tape.mk'_head, ListBlank.head_cons, ListBlank.tail_cons, Bool.false_eq_true, ↓reduceIte, ListBlank.cons_mk]; subst hM₀
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Option.map_some, Tape.write_self]; subst hM₀
  refine rtrans (t₁ := rest.length + 1) (c₂ := ⟨.expBackRem, (Tape.mk' (ListBlank.mk []) (ListBlank.mk (rlist ++ none :: acc'))).move .left⟩) (by omega) ⟨rlist.length, by simp [rlist], by
    simpa [ListBlank.append_mk, List.append_assoc] using scanLeft (compiledMachine spec M) (.expBackRem) Option.isSome
      (fun x hx => by cases x <;> simp [compiledMachine] at hx ⊢) rlist hrall (ListBlank.mk []) (ListBlank.mk (none :: acc'))⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Tape.move_left_mk', Tape.mk'_head, ListBlank.head_cons, ListBlank.head_mk, List.headI_nil, option_default_eq_none, Option.map_some, Tape.move_right_mk', ListBlank.tail_mk, List.tail_nil, listBlank_cons_none_empty, ListBlank.tail_cons]; subst hM₀
  simpa [rlist, acc', List.append_assoc] using (ReachesIn.refl _ _).mono (by omega)

private lemma expand_nonempty (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) :
    ∀ (rest : Word) (a : Bool) (acc : List (Option Bool)), (∀ x ∈ acc, x.isSome = true) →
      ReachesIn (compiledMachine spec M)
        ⟨.expLoop, Tape.mk' (ListBlank.mk []) (ListBlank.mk ((a :: rest).map some ++ [none] ++ acc))⟩
        ⟨.simRead default 0 (fun _ => none), Tape.mk' (ListBlank.mk []) (ListBlank.mk (acc ++ ((a :: rest).map spec.embed).flatMap encList))⟩
        ((rest.length + 1) * (2 * rest.length + 2 * acc.length + 2 * blockSize Γ * rest.length + 3 * blockSize Γ + 14))
  | [], a, acc, hacc => by simpa using (expand_step_last spec M a acc hacc).mono (by omega)
  | b :: rest, a, acc, hacc => by
    have hacc' : ∀ x ∈ acc ++ encList (spec.embed a), x.isSome = true := fun x hx =>
      (List.mem_append.mp hx).elim (hacc x) (encList_allSome (spec.embed_ne_default a) x)
    have hcomb := (expand_step_cons spec M a b rest acc hacc).trans (expand_nonempty spec M rest b (acc ++ encList (spec.embed a)) hacc')
    rw [show acc ++ encList (spec.embed a) ++ ((b :: rest).map spec.embed).flatMap encList =
      acc ++ ((a :: b :: rest).map spec.embed).flatMap encList by simp [List.append_assoc]] at hcomb
    refine hcomb.mono ?_; simp only [List.length_append, encList_length, List.length_cons]; nlinarith

private lemma expand_full (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) (xs : Word) :
    ReachesIn (compiledMachine spec M) (TM0.init (xs.map some))
      ⟨.simRead default 0 (fun _ => none), trTape (TM0.init (xs.map spec.embed) : TM0.Cfg Γ Λ).Tape⟩
      ((xs.length + 1) * (2 * xs.length + 2 * blockSize Γ * xs.length + 3 * blockSize Γ + 14)) := by
  rw [show trTape (TM0.init (xs.map spec.embed) : TM0.Cfg Γ Λ).Tape =
    Tape.mk' (ListBlank.mk []) (ListBlank.mk ((xs.map spec.embed).flatMap encList)) by
    simp [TM0.init, Tape.mk₁, Tape.mk₂, trTape, trTape', ListBlank.flatMap_mk]]
  cases xs with
  | nil =>
    exact (ReachesIn.step (by simp [TM0.init, Tape.mk₁, Tape.mk₂, TM0.step, compiledMachine])).mono (by simp)
  | cons a rest =>
    rw [show (TM0.init ((a :: rest).map some) : TM0.Cfg (Option Bool) (CState Γ Λ)) =
      ⟨.expLoop, Tape.mk' (ListBlank.mk []) (ListBlank.mk ((a :: rest).map some ++ [none] ++ []))⟩ by
      simp only [TM0.init, Tape.mk₁, Tape.mk₂, List.append_nil]; congr 2; exact (listBlank_mk_append_default _).symm]
    have h' : ReachesIn (compiledMachine spec M)
        ⟨.expLoop, Tape.mk' (ListBlank.mk []) (ListBlank.mk ((a :: rest).map some ++ [none] ++ []))⟩
        ⟨.simRead default 0 (fun _ => none), Tape.mk' (ListBlank.mk []) (ListBlank.mk (((a :: rest).map spec.embed).flatMap encList))⟩
        ((rest.length + 1) * (2 * rest.length + 2 * blockSize Γ * rest.length + 3 * blockSize Γ + 14)) := by
      simpa only [List.nil_append, List.length_nil, Nat.mul_zero, Nat.add_zero] using expand_nonempty spec M rest a [] (by simp)
    refine h'.mono ?_; simp only [List.length_cons]; nlinarith

private lemma cmpRead_reaches (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) (a : Bool) :
    ∀ r (hr : 0 < r) (hrle : r ≤ blockSize Γ) (L' R' : ListBlank (Option Bool)) (v : Fin (blockSize Γ) → Option Bool),
      (∀ j : Fin (blockSize Γ), j.val < blockSize Γ - r → v j = encVec (spec.embed a) j) →
      (tick (compiledMachine spec M))^[2 * r]
        (some ⟨.cmpReadWrite ⟨blockSize Γ - r, by omega⟩ v,
          Tape.mk' L' (ListBlank.append (List.ofFn (fun j : Fin r => encVec (spec.embed a) ⟨blockSize Γ - r + j.val, by omega⟩)) R')⟩) =
        some ⟨.cmpCheckLast a, Tape.mk' (ListBlank.append (List.replicate r none) L') R'⟩
  | 0, h0, _, _, _, _, _ => by omega
  | r + 1, _, hrle, L', R', v, hv => by
    let i := blockSize Γ - (r + 1); have hi : i < blockSize Γ := by omega
    let v' := Function.update v ⟨i, hi⟩ (encVec (spec.embed a) ⟨i, hi⟩)
    have hv' : ∀ j : Fin (blockSize Γ), j.val < blockSize Γ - r → v' j = encVec (spec.embed a) j := by
      intro j hj; by_cases hji : j = ⟨i, hi⟩
      · subst hji; simp [v']
      · simp only [v', Function.update_of_ne hji]; exact hv j (by have : j.val ≠ i := fun h => hji (Fin.ext h); omega)
    have hstep1 : tick (compiledMachine spec M)
        (some ⟨.cmpReadWrite ⟨i, hi⟩ v,
          Tape.mk' L' (ListBlank.append (encVec (spec.embed a) ⟨i, hi⟩ ::
            List.ofFn (fun j : Fin r => encVec (spec.embed a) ⟨i + (j.val + 1), by omega⟩)) R')⟩) =
        some ⟨.cmpReadMove ⟨i, hi⟩ v',
          Tape.mk' L' (ListBlank.append (none :: List.ofFn (fun j : Fin r => encVec (spec.embed a) ⟨i + (j.val + 1), by omega⟩)) R')⟩ := by
      simp [tick, TM0.step, compiledMachine, ListBlank.append, v']
    cases r with
    | zero =>
      have hnot : ¬ (i + 1 < blockSize Γ) := by omega
      have hdec : decide (decVec v' = spec.embed true) = a := by
        rw [show v' = encVec (spec.embed a) from funext fun j => hv' j (by omega), decVec_encVec]
        cases a with | false => exact decide_eq_false spec.embed_ne | true => exact decide_eq_true rfl
      have hstep1' : tick (compiledMachine spec M)
          (some ⟨.cmpReadWrite ⟨i, hi⟩ v, Tape.mk' L' (ListBlank.append [encVec (spec.embed a) ⟨i, hi⟩] R')⟩) =
          some ⟨.cmpReadMove ⟨i, hi⟩ v', Tape.mk' L' (ListBlank.append [none] R')⟩ := by simpa [List.ofFn_zero] using hstep1
      have hstep2 : tick (compiledMachine spec M)
          (some ⟨.cmpReadMove ⟨i, hi⟩ v', Tape.mk' L' (ListBlank.append [none] R')⟩) =
          some ⟨.cmpCheckLast a, Tape.mk' (L'.cons none) R'⟩ := by
        simp [tick, TM0.step, compiledMachine, hnot, hdec, ListBlank.append]
      change (tick (compiledMachine spec M))^[2] (some ⟨.cmpReadWrite ⟨i, hi⟩ v,
        Tape.mk' L' (ListBlank.append (List.ofFn (fun j : Fin 1 => encVec (spec.embed a) ⟨i + j.val, by omega⟩)) R')⟩) = _
      rw [show List.ofFn (fun j : Fin 1 => encVec (spec.embed a) ⟨i + j.val, by omega⟩) = [encVec (spec.embed a) ⟨i, hi⟩] by simp [List.ofFn_succ],
        Function.iterate_succ_apply, hstep1', Function.iterate_one, hstep2]; rfl
    | succ r' =>
      have hlt : i + 1 < blockSize Γ := by omega
      have hstep2 : tick (compiledMachine spec M)
          (some ⟨.cmpReadMove ⟨i, hi⟩ v', Tape.mk' L' (ListBlank.append (none ::
            List.ofFn (fun j : Fin (r' + 1) => encVec (spec.embed a) ⟨i + (j.val + 1), by omega⟩)) R')⟩) =
          some ⟨.cmpReadWrite ⟨i + 1, hlt⟩ v', Tape.mk' (L'.cons none)
            (ListBlank.append (List.ofFn (fun j : Fin (r' + 1) => encVec (spec.embed a) ⟨i + (j.val + 1), by omega⟩)) R')⟩ := by
        simp [tick, TM0.step, compiledMachine, hlt, ListBlank.append]
      rw [show 2 * (r' + 1 + 1) = 2 * (r' + 1) + 1 + 1 by omega]
      change (tick (compiledMachine spec M))^[2 * (r' + 1) + 1 + 1] (some ⟨.cmpReadWrite ⟨i, hi⟩ v,
        Tape.mk' L' (ListBlank.append (List.ofFn (fun j : Fin (r' + 1 + 1) => encVec (spec.embed a) ⟨i + j.val, by omega⟩)) R')⟩) = _
      rw [show List.ofFn (fun j : Fin (r' + 1 + 1) => encVec (spec.embed a) ⟨i + j.val, by omega⟩) =
        encVec (spec.embed a) ⟨i, hi⟩ :: List.ofFn (fun j : Fin (r' + 1) => encVec (spec.embed a) ⟨i + (j.val + 1), by omega⟩) by rw [List.ofFn_succ]; rfl,
        Function.iterate_succ_apply, hstep1, Function.iterate_succ_apply, hstep2,
        show (⟨i + 1, hlt⟩ : Fin (blockSize Γ)) = ⟨blockSize Γ - (r' + 1), by omega⟩ from Fin.ext (by dsimp only [i]; omega),
        show List.ofFn (fun j : Fin (r' + 1) => encVec (spec.embed a) ⟨i + (j.val + 1), by omega⟩) =
          List.ofFn (fun j : Fin (r' + 1) => encVec (spec.embed a) ⟨blockSize Γ - (r' + 1) + j.val, by omega⟩) by
          apply List.ofFn_inj.mpr; funext j; congr 1; apply Fin.ext; simp only [i]; omega,
        cmpRead_reaches spec M a (r' + 1) (Nat.succ_pos r') (by omega) (L'.cons none) R' v' hv']
      congr 3; rw [← listBlank_append_singleton_right, ← List.replicate_succ']

private lemma cmpRead_full (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) (a : Bool) (L R : ListBlank (Option Bool)) :
    ReachesIn (compiledMachine spec M) ⟨.cmpLoop, Tape.mk' L (ListBlank.append (encList (spec.embed a)) R)⟩
      ⟨.cmpCheckLast a, Tape.mk' (ListBlank.append (List.replicate (blockSize Γ) none) L) R⟩ (2 * blockSize Γ + 1) := by
  have hb := blockSize_pos Γ
  have hhd_some : (ListBlank.append (encList (spec.embed a)) R).head.isSome = true := by
    have hpos : 0 < (encList (spec.embed a)).length := by rw [encList_length]; exact hb
    rcases List.exists_cons_of_length_pos hpos with ⟨x, xs, hx⟩
    have hxmem : x ∈ encList (spec.embed a) := by rw [hx]; exact List.mem_cons_self
    rw [hx]; simpa [ListBlank.append] using encList_allSome (spec.embed_ne_default a) x hxmem
  cases hhd : (ListBlank.append (encList (spec.embed a)) R).head with
  | none => rw [hhd] at hhd_some; simp at hhd_some
  | some bit =>
    have hstep : TM0.step (compiledMachine spec M) ⟨.cmpLoop, Tape.mk' L (ListBlank.append (encList (spec.embed a)) R)⟩ =
        some ⟨.cmpReadWrite ⟨0, hb⟩ (fun _ => none), Tape.mk' L (ListBlank.append (encList (spec.embed a)) R)⟩ := by
      simp only [TM0.step, compiledMachine, Tape.mk'_head, hhd, Option.map_some, Tape.write_mk']
      congr 2; rw [← hhd, ListBlank.cons_head_tail]
    refine ((ReachesIn.step hstep).trans ⟨2 * blockSize Γ, le_rfl, ?_⟩).mono (by omega)
    have hr := cmpRead_reaches spec M a (blockSize Γ) hb le_rfl L R (fun _ => none) (by intro j hj; omega)
    rw [show (⟨0, hb⟩ : Fin (blockSize Γ)) = ⟨blockSize Γ - blockSize Γ, by omega⟩ from Fin.ext (by simp),
      ← show List.ofFn (fun j : Fin (blockSize Γ) => encVec (spec.embed a) ⟨blockSize Γ - blockSize Γ + j.val, by omega⟩) =
        encList (spec.embed a) by apply List.ofFn_inj.mpr; funext j; congr 1; apply Fin.ext; simp]
    exact hr

private lemma compact_step_last (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ)
    (a : Bool) (acc : Word) (L : ListBlank (Option Bool)) :
    ∃ L', ReachesIn (compiledMachine spec M)
      ⟨.cmpLoop, Tape.mk' L (ListBlank.mk (encList (spec.embed a) ++ [none] ++ acc.map some))⟩
      ⟨.halt, Tape.mk' L' (ListBlank.mk ((acc ++ [a]).map some))⟩ (2 * acc.length + 2 * blockSize Γ + 8) := by
  let L₁ := ListBlank.append (List.replicate (blockSize Γ) none) L
  have hacc : ∀ x ∈ acc.map some, x.isSome = true := by intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
  refine ⟨L₁.cons none, ?_⟩
  refine rtrans (t₁ := 2 * blockSize Γ + 1) (c₂ := ⟨.cmpCheckLast a, Tape.mk' L₁ (ListBlank.mk (none :: acc.map some))⟩) (by omega)
    (by simpa [L₁, ListBlank.append_mk, List.append_assoc] using cmpRead_full spec M a L (ListBlank.mk (none :: acc.map some))) ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Tape.mk'_head, ListBlank.head_mk, List.headI_cons, Tape.move_right_mk', ListBlank.tail_mk, List.tail_cons, Option.map_some]; subst hM₀
  refine rtrans (t₁ := acc.length) (c₂ := ⟨.cmpSkipAcc true a, Tape.mk' (ListBlank.append (acc.map some).reverse (L₁.cons none)) (ListBlank.mk [])⟩) (by omega) ⟨(acc.map some).length, by simp, by
    simpa [ListBlank.append_mk] using scanRight (compiledMachine spec M) (.cmpSkipAcc true a) Option.isSome
      (fun x hx => by cases x <;> simp [compiledMachine] at hx ⊢) (acc.map some) hacc (L₁.cons none) (ListBlank.mk [])⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Tape.mk'_head, ListBlank.head_mk, List.headI_nil, option_default_eq_none, Option.map_some, Tape.write_mk', ListBlank.tail_mk, List.tail_nil, listBlank_cons_none_empty]; subst hM₀
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Option.map_some, Tape.write_mk', ListBlank.tail_mk, List.tail_nil, ListBlank.cons_mk]; subst hM₀
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Option.map_some]; subst hM₀
  refine rtrans (t₁ := acc.length) (c₂ := ⟨.cmpBackAcc true, (Tape.mk' (L₁.cons none) (ListBlank.mk ((acc ++ [a]).map some))).move .left⟩) (by omega) ⟨(acc.map some).length, by simp, by
    simpa [ListBlank.append_mk, List.map_append] using scanLeft (compiledMachine spec M) (.cmpBackAcc true) Option.isSome
      (fun x hx => by cases x <;> simp [compiledMachine] at hx ⊢) (acc.map some) hacc (L₁.cons none) (ListBlank.mk [some a])⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Tape.move_left_mk', Tape.mk'_head, ListBlank.head_cons, ListBlank.tail_cons, ↓reduceIte, Option.map_some, Tape.move_right_mk']; subst hM₀
  exact (ReachesIn.refl _ _).mono (by omega)

private lemma compact_step_cons (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ)
    (a b : Bool) (rest acc : Word) (L : ListBlank (Option Bool)) :
    ReachesIn (compiledMachine spec M)
      ⟨.cmpLoop, Tape.mk' L (ListBlank.mk (((a :: b :: rest).map spec.embed).flatMap encList ++ [none] ++ acc.map some))⟩
      ⟨.cmpLoop, Tape.mk' (ListBlank.append (List.replicate (blockSize Γ) none) L)
        (ListBlank.mk (((b :: rest).map spec.embed).flatMap encList ++ [none] ++ (acc ++ [a]).map some))⟩
      (2 * blockSize Γ * (rest.length + 1) + 2 * acc.length + 2 * blockSize Γ + 14) := by
  let L₁ := ListBlank.append (List.replicate (blockSize Γ) none) L
  let remBlocks := ((b :: rest).map spec.embed).flatMap encList
  have hrem_len : remBlocks.length = (rest.length + 1) * blockSize Γ := by
    simp only [remBlocks, List.length_flatMap, List.map_map, Function.comp_def, encList_length,
      List.map_const', List.sum_replicate, smul_eq_mul, List.length_cons]
  have hrem_all : ∀ x ∈ remBlocks, x.isSome = true := by
    intro x hx; simp only [remBlocks, List.mem_flatMap, List.mem_map] at hx
    rcases hx with ⟨_, ⟨c, _, rfl⟩, hxc⟩; exact encList_allSome (spec.embed_ne_default c) x hxc
  rcases List.exists_cons_of_length_pos (by rw [hrem_len]; exact Nat.mul_pos (Nat.succ_pos _) (blockSize_pos Γ)) with ⟨x₀, remTail, hrem_eq⟩
  rcases Option.isSome_iff_exists.mp (hrem_all x₀ (by rw [hrem_eq]; exact List.mem_cons_self)) with ⟨bit₀, rfl⟩
  let Lsep := (ListBlank.append remBlocks.reverse L₁).cons none
  have hacc : ∀ x ∈ acc.map some, x.isSome = true := by intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
  have htail_le : remTail.length ≤ remBlocks.length := by rw [hrem_eq]; simp
  have hL₁_head : L₁.head = none := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (blockSize_pos Γ)) with ⟨b', hb'⟩
    simp [L₁, hb', List.replicate_succ, ListBlank.append]
  have hbud : 2 * blockSize Γ + 1 + 1 + remTail.length + 1 + acc.length + 1 + 1 + 1 + acc.length + 1 + 1 + remBlocks.length + 1 ≤
      2 * blockSize Γ * (rest.length + 1) + 2 * acc.length + 2 * blockSize Γ + 14 := by
    rw [hrem_len] at htail_le ⊢; nlinarith
  have hread : ReachesIn (compiledMachine spec M)
      ⟨.cmpLoop, Tape.mk' L (ListBlank.mk (((a :: b :: rest).map spec.embed).flatMap encList ++ [none] ++ acc.map some))⟩
      ⟨.cmpCheckLast a, Tape.mk' L₁ (ListBlank.mk (remBlocks ++ [none] ++ acc.map some))⟩ (2 * blockSize Γ + 1) := by
    rw [show ((a :: b :: rest).map spec.embed).flatMap encList ++ [none] ++ acc.map some =
      encList (spec.embed a) ++ (remBlocks ++ [none] ++ acc.map some) by simp [remBlocks, List.append_assoc],
      ← ListBlank.append_mk]
    exact cmpRead_full spec M a L (ListBlank.mk (remBlocks ++ [none] ++ acc.map some))
  refine rtrans (t₁ := 2 * blockSize Γ + 1) (by omega) hread ?_
  rw [hrem_eq]
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, List.cons_append, Tape.mk'_head, ListBlank.head_mk, List.headI_cons, Tape.move_right_mk', ListBlank.tail_mk, List.tail_cons, Option.map_some]; subst hM₀
  refine rtrans (t₁ := remTail.length) (c₂ := ⟨.cmpSkipRem a, Tape.mk' (ListBlank.append remBlocks.reverse L₁) (ListBlank.mk (none :: acc.map some))⟩) (by omega) ⟨remTail.length, le_rfl, by
    simpa [hrem_eq, ListBlank.append_mk, List.append_assoc, List.reverse_cons, listBlank_append_singleton_right] using
      scanRight (compiledMachine spec M) (.cmpSkipRem a) Option.isSome (fun x hx => by cases x <;> simp [compiledMachine] at hx ⊢)
        remTail (fun x hx => hrem_all x (by rw [hrem_eq]; exact List.mem_cons_of_mem _ hx)) (L₁.cons (some bit₀)) (ListBlank.mk (none :: acc.map some))⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Tape.mk'_head, ListBlank.head_mk, List.headI_cons, Tape.move_right_mk', ListBlank.tail_mk, List.tail_cons, Option.map_some]; subst hM₀
  refine rtrans (t₁ := acc.length) (c₂ := ⟨.cmpSkipAcc false a, Tape.mk' (ListBlank.append (acc.map some).reverse Lsep) (ListBlank.mk [])⟩) (by omega) ⟨(acc.map some).length, by simp, by
    simpa [Lsep, ListBlank.append_mk] using scanRight (compiledMachine spec M) (.cmpSkipAcc false a) Option.isSome
      (fun x hx => by cases x <;> simp [compiledMachine] at hx ⊢) (acc.map some) hacc Lsep (ListBlank.mk [])⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Tape.mk'_head, ListBlank.head_mk, List.headI_nil, option_default_eq_none, Option.map_some, Tape.write_mk', ListBlank.tail_mk, List.tail_nil, listBlank_cons_none_empty]; subst hM₀
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Option.map_some, Tape.write_mk', ListBlank.tail_mk, List.tail_nil, ListBlank.cons_mk]; subst hM₀
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Option.map_some]; subst hM₀
  refine rtrans (t₁ := acc.length) (c₂ := ⟨.cmpBackAcc false, (Tape.mk' Lsep (ListBlank.mk ((acc ++ [a]).map some))).move .left⟩) (by omega) ⟨(acc.map some).length, by simp, by
    simpa [ListBlank.append_mk, List.map_append] using scanLeft (compiledMachine spec M) (.cmpBackAcc false) Option.isSome
      (fun x hx => by cases x <;> simp [compiledMachine] at hx ⊢) (acc.map some) hacc Lsep (ListBlank.mk [some a])⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Lsep, Tape.move_left_mk', Tape.mk'_head, ListBlank.head_cons, ListBlank.tail_cons, Bool.false_eq_true, ↓reduceIte, ListBlank.cons_mk]; subst hM₀
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Option.map_some, Tape.write_self]; subst hM₀
  refine rtrans (t₁ := remBlocks.length) (c₂ := ⟨.cmpBackRem, (Tape.mk' L₁ (ListBlank.mk (remBlocks ++ none :: (acc ++ [a]).map some))).move .left⟩) (by omega) ⟨remBlocks.length, le_rfl, by
    simpa [ListBlank.append_mk, List.append_assoc] using scanLeft (compiledMachine spec M) (.cmpBackRem) Option.isSome
      (fun x hx => by cases x <;> simp [compiledMachine] at hx ⊢) remBlocks hrem_all L₁ (ListBlank.mk (none :: (acc ++ [a]).map some))⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compiledMachine, Tape.move_left_mk', Tape.mk'_head, ListBlank.head_cons, hL₁_head, Option.map_some, Tape.move_right_mk', ListBlank.tail_cons]; subst hM₀
  rw [show L₁.tail.cons none = L₁ by rw [← hL₁_head, ListBlank.cons_head_tail]]
  simpa [remBlocks, List.append_assoc] using (ReachesIn.refl _ _).mono (by omega)

private lemma compact_nonempty (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) :
    ∀ (rest : Word) (a : Bool) (acc : Word) (L : ListBlank (Option Bool)),
      ∃ L', ReachesIn (compiledMachine spec M)
        ⟨.cmpLoop, Tape.mk' L (ListBlank.mk (((a :: rest).map spec.embed).flatMap encList ++ [none] ++ acc.map some))⟩
        ⟨.halt, Tape.mk' L' (ListBlank.mk ((acc ++ (a :: rest)).map some))⟩
        ((rest.length + 1) * (2 * blockSize Γ * (rest.length + 1) + 2 * acc.length + 2 * rest.length + 2 * blockSize Γ + 14))
  | [], a, acc, L => by
    rcases compact_step_last spec M a acc L with ⟨L', h⟩
    exact ⟨L', by simpa using h.mono (by nlinarith)⟩
  | b :: rest, a, acc, L => by
    rcases compact_nonempty spec M rest b (acc ++ [a]) (ListBlank.append (List.replicate (blockSize Γ) none) L) with ⟨L', h2⟩
    refine ⟨L', ?_⟩
    have hcomb := (compact_step_cons spec M a b rest acc L).trans h2
    rw [show acc ++ [a] ++ b :: rest = acc ++ a :: b :: rest by simp [List.append_assoc]] at hcomb
    refine hcomb.mono ?_; simp only [List.length_append, List.length_cons, List.length_nil]; nlinarith

private lemma compact_full (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) (out : Word) (L : ListBlank (Option Bool)) :
    ∃ L', ReachesIn (compiledMachine spec M)
      ⟨.cmpLoop, Tape.mk' L (ListBlank.mk ((out.map spec.embed).flatMap encList))⟩
      ⟨.halt, Tape.mk' L' (ListBlank.mk (out.map some))⟩
      ((out.length + 1) * (2 * blockSize Γ * (out.length + 1) + 2 * out.length + 2 * blockSize Γ + 14)) := by
  cases out with
  | nil =>
    exact ⟨L, (ReachesIn.step (by simp [TM0.step, compiledMachine])).mono (by simp)⟩
  | cons a rest =>
    rw [show ListBlank.mk (((a :: rest).map spec.embed).flatMap encList) =
      ListBlank.mk (((a :: rest).map spec.embed).flatMap encList ++ [none] ++ ([] : Word).map some) by
      simp only [List.map_nil, List.append_nil]; exact (listBlank_mk_append_default _).symm]
    rcases compact_nonempty spec M rest a [] L with ⟨L', h⟩
    refine ⟨L', ?_⟩
    have h' : ReachesIn (compiledMachine spec M)
        ⟨.cmpLoop, Tape.mk' L (ListBlank.mk (((a :: rest).map spec.embed).flatMap encList ++ [none] ++ ([] : Word).map some))⟩
        ⟨.halt, Tape.mk' L' (ListBlank.mk ((a :: rest).map some))⟩
        ((rest.length + 1) * (2 * blockSize Γ * (rest.length + 1) + 2 * rest.length + 2 * blockSize Γ + 14)) := by
      simpa only [List.nil_append, List.length_nil, Nat.mul_zero, Nat.add_zero] using h
    refine h'.mono ?_; simp only [List.length_cons]; nlinarith

theorem compile_finTM0 [Fintype Λ] {ι : Type} {inp out : ι → Word}
    (spec : AlphabetSpec Γ) (M : TM0.Machine Γ Λ) (c k : ℕ)
    (hrun : ∀ i, ∃ z, ReachesIn M (TM0.init ((inp i).map spec.embed)) z (c * ((inp i).length + 1) ^ k) ∧
      TM0.step M z = none ∧ z.Tape.right₀ = ListBlank.mk ((out i).map spec.embed)) :
    PolyTransduces inp out := by
  let b := blockSize Γ
  let C := (5 * b + 16) + (c + 1) * (5 * b + 5) + (c + 1) * (c + 1) * (4 * b + 16)
  let K := 2 * (k + 1)
  apply relabel_polyTransduces (compiledMachine spec M) C K
  intro i
  rcases hrun i with ⟨z, ⟨steps, hsteps_le, hev⟩, hhalt, hout⟩
  let n := (inp i).length; let m := (out i).length
  have hm_le : m ≤ n + steps := by
    have hr := rightSupport_iter steps hev (rightSupport_init ((inp i).map spec.embed)); rw [List.length_map] at hr
    by_contra hlt; have hlt' : n + steps < m := Nat.lt_of_not_ge hlt
    have h1 : z.Tape.nth ((n + steps : ℕ) : ℤ) = default := hr (n + steps) le_rfl
    have h2 := congrArg (fun lb => lb.nth (n + steps)) hout
    rw [Tape.right₀_nth, h1, ListBlank.nth_mk, List.getI_eq_getElem _ (by simp; omega)] at h2
    simp only [List.getElem_map] at h2; exact spec.embed_ne_default _ h2.symm
  have htr_z : trTape z.Tape = Tape.mk' (z.Tape.left.flatMap (fun g => (encList g).reverse) encList_rev_default_exists)
      (ListBlank.mk (((out i).map spec.embed).flatMap encList)) := by simp [trTape, trTape', hout, ListBlank.flatMap_mk]
  rcases compact_full spec M (out i) (z.Tape.left.flatMap (fun g => (encList g).reverse) encList_rev_default_exists) with ⟨L', h4⟩
  rw [← htr_z] at h4
  refine ⟨⟨.halt, Tape.mk' L' (ListBlank.mk ((out i).map some))⟩, ?_, rfl, by simp⟩
  have htot := (expand_full spec M (inp i)).trans (sim_iter spec M steps _ z hev) |>.trans (sim_halt spec M z hhalt) |>.trans h4
  refine htot.mono ?_
  have hpow1 : n + 1 ≤ (n + 1) ^ (k + 1) := by simpa using Nat.le_self_pow (Nat.succ_ne_zero k) (n + 1)
  have hpowk : (n + 1) ^ k ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ k)
  have hsteps_bound : steps ≤ c * (n + 1) ^ (k + 1) := le_trans hsteps_le (Nat.mul_le_mul_left c hpowk)
  have hm_bound : m + 1 ≤ (c + 1) * (n + 1) ^ (k + 1) := by
    calc m + 1 ≤ (n + 1) + steps := by omega
      _ ≤ (n + 1) ^ (k + 1) + c * (n + 1) ^ (k + 1) := Nat.add_le_add hpow1 hsteps_bound
      _ = (c + 1) * (n + 1) ^ (k + 1) := by ring
  let P := (n + 1) ^ (k + 1)
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hPP : P ≤ P * P := Nat.le_mul_of_pos_right P hP1
  have h1PP : 1 ≤ P * P := le_trans hP1 hPP
  have hP2 : P * P = (n + 1) ^ K := by simp only [P, K, ← Nat.pow_add, two_mul]
  have h_e1 : (n + 1) * (2 * n + 2 * b * n + 3 * b + 14) ≤ (5 * b + 16) * (P * P) := by
    have ha0 : 2 * n + 2 * b * n + 3 * b + 14 ≤ (5 * b + 16) * (n + 1) := by
      have : 2 * b * n ≤ 5 * b * n := Nat.mul_le_mul_right n (by omega)
      calc 2 * n + 2 * b * n + 3 * b + 14 ≤ (2 * b * n + 3 * b) + 16 * n + 16 := by omega
        _ ≤ (5 * b * n + 5 * b) + 16 * n + 16 := by omega
        _ = (5 * b + 16) * (n + 1) := by ring
    calc (n + 1) * (2 * n + 2 * b * n + 3 * b + 14) ≤ P * ((5 * b + 16) * P) :=
          Nat.mul_le_mul hpow1 (le_trans ha0 (Nat.mul_le_mul_left _ hpow1))
      _ = (5 * b + 16) * (P * P) := by ring
  have h_e2 : steps * (5 * b + 3) + (2 * b + 2) ≤ (c + 1) * (5 * b + 5) * (P * P) := by
    have h2a : steps * (5 * b + 3) ≤ c * (5 * b + 5) * (P * P) := by
      calc steps * (5 * b + 3) ≤ (c * P) * (5 * b + 5) := Nat.mul_le_mul hsteps_bound (by omega)
        _ = c * (5 * b + 5) * P := by ring
        _ ≤ c * (5 * b + 5) * (P * P) := Nat.mul_le_mul_left _ hPP
    have h2b : 2 * b + 2 ≤ (5 * b + 5) * (P * P) := le_trans (by omega) (Nat.mul_le_mul_left (5 * b + 5) h1PP)
    calc steps * (5 * b + 3) + (2 * b + 2) ≤ c * (5 * b + 5) * (P * P) + (5 * b + 5) * (P * P) := Nat.add_le_add h2a h2b
      _ = (c + 1) * (5 * b + 5) * (P * P) := by ring
  have h_e3 : (m + 1) * (2 * b * (m + 1) + 2 * m + 2 * b + 14) ≤ (c + 1) * (c + 1) * (4 * b + 16) * (P * P) := by
    have ha0 : 2 * b * (m + 1) + 2 * m + 2 * b + 14 ≤ (4 * b + 16) * (m + 1) := by
      have : 2 * b ≤ 2 * b * (m + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
      calc 2 * b * (m + 1) + 2 * m + 2 * b + 14 ≤ 2 * b * (m + 1) + 2 * b * (m + 1) + 16 * (m + 1) := by omega
        _ = (4 * b + 16) * (m + 1) := by ring
    calc (m + 1) * (2 * b * (m + 1) + 2 * m + 2 * b + 14) ≤ ((c + 1) * P) * ((4 * b + 16) * ((c + 1) * P)) :=
          Nat.mul_le_mul hm_bound (le_trans ha0 (Nat.mul_le_mul_left _ hm_bound))
      _ = (c + 1) * (c + 1) * (4 * b + 16) * (P * P) := by ring
  rw [← hP2]
  calc (n + 1) * (2 * n + 2 * b * n + 3 * b + 14) + steps * (5 * b + 3) + (2 * b + 2) +
        (m + 1) * (2 * b * (m + 1) + 2 * m + 2 * b + 14)
      = (n + 1) * (2 * n + 2 * b * n + 3 * b + 14) + (steps * (5 * b + 3) + (2 * b + 2)) +
        (m + 1) * (2 * b * (m + 1) + 2 * m + 2 * b + 14) := by ring
    _ ≤ (5 * b + 16) * (P * P) + (c + 1) * (5 * b + 5) * (P * P) + (c + 1) * (c + 1) * (4 * b + 16) * (P * P) :=
        Nat.add_le_add (Nat.add_le_add h_e1 h_e2) h_e3
    _ = C * (P * P) := by simp only [C]; ring

end BlockCompiler

section PolyTransducesComp

inductive CompSym where | blank | cell (a : Option Bool) | here deriving DecidableEq
instance : Inhabited CompSym := ⟨.blank⟩
@[simp] lemma compSym_default_eq_blank : (default : CompSym) = .blank := rfl
@[simp] lemma listBlank_mk_singleton_blank : ListBlank.mk [CompSym.blank] = ListBlank.mk [] := listBlank_cons_default_empty
@[simp] lemma listBlank_cons_blank_empty : ListBlank.cons CompSym.blank (ListBlank.mk []) = ListBlank.mk [] := listBlank_cons_default_empty

instance : Fintype CompSym :=
  Fintype.ofEquiv (Fin 5)
    ⟨fun | 0 => .blank | 1 => .cell none | 2 => .cell (some false) | 3 => .cell (some true) | 4 => .here,
     fun | .blank => 0 | .cell none => 1 | .cell (some false) => 2 | .cell (some true) => 3 | .here => 4,
     fun x => by fin_cases x <;> rfl, fun x => by rcases x with _ | (_ | _ | _) | _ <;> rfl⟩

def compSpec : AlphabetSpec CompSym where
  embed b := .cell (some b)
  embed_ne_default b := by cases b <;> decide
  embed_ne := by decide

def compSim : PointedMap CompSym (Option Bool) := ⟨fun | .blank => none | .cell a => a | .here => none, rfl⟩

inductive CompState (s₁ s₂ : ℕ) where
  | p1Touch (q : Fin (s₁ + 1)) | p1 (q : Fin (s₁ + 1)) | p1Move (q : Fin (s₁ + 1)) (d : Dir)
  | p2StepLeft (a : Option Bool) | p2GoLeft (a : Option Bool) | p2EraseRight (a : Option Bool) | p2EraseMove (a : Option Bool)
  | p3Touch (q : Fin (s₂ + 1)) | p3 (q : Fin (s₂ + 1)) | p3Move (q : Fin (s₂ + 1)) (d : Dir)
  | p4Start | p4EraseEmpty | p4EraseEmptyMove | p4GoRight (b : Bool)
  | p4EraseTrail (b : Bool) | p4EraseTrailMove (b : Bool) | p4GoBack (b : Bool) | halt

instance {s₁ s₂ : ℕ} : Inhabited (CompState s₁ s₂) := ⟨.p1Touch 0⟩
@[simp] lemma compState_default_eq {s₁ s₂ : ℕ} : (default : CompState s₁ s₂) = .p1Touch 0 := rfl

noncomputable instance {s₁ s₂ : ℕ} : Fintype (CompState s₁ s₂) := by
  classical
  haveI : Fintype Dir := Fintype.ofEquiv Bool
    ⟨fun x => if x then .right else .left, fun d => match d with | .left => false | .right => true,
     fun x => by cases x <;> rfl, fun d => by cases d <;> rfl⟩
  let T := Fin 18 × Option (Fin (s₁ + 1)) × Option (Fin (s₂ + 1)) × Option Dir × Option (Option Bool) × Option Bool
  let n := @Option.none
  let toT : CompState s₁ s₂ → T
    | .p1Touch q => (0,some q,n,n,n,n) | .p1 q => (1,some q,n,n,n,n) | .p1Move q d => (2,some q,n,some d,n,n)
    | .p2StepLeft a => (3,n,n,n,some a,n) | .p2GoLeft a => (4,n,n,n,some a,n)
    | .p2EraseRight a => (5,n,n,n,some a,n) | .p2EraseMove a => (6,n,n,n,some a,n)
    | .p3Touch q => (7,n,some q,n,n,n) | .p3 q => (8,n,some q,n,n,n) | .p3Move q d => (9,n,some q,some d,n,n)
    | .p4Start => (10,n,n,n,n,n) | .p4EraseEmpty => (11,n,n,n,n,n) | .p4EraseEmptyMove => (12,n,n,n,n,n)
    | .p4GoRight b => (13,n,n,n,n,some b) | .p4EraseTrail b => (14,n,n,n,n,some b)
    | .p4EraseTrailMove b => (15,n,n,n,n,some b) | .p4GoBack b => (16,n,n,n,n,some b) | .halt => (17,n,n,n,n,n)
  let fromT : T → Option (CompState s₁ s₂)
    | (0,some q,_,_,_,_) => some (.p1Touch q) | (1,some q,_,_,_,_) => some (.p1 q) | (2,some q,_,some d,_,_) => some (.p1Move q d)
    | (3,_,_,_,some a,_) => some (.p2StepLeft a) | (4,_,_,_,some a,_) => some (.p2GoLeft a)
    | (5,_,_,_,some a,_) => some (.p2EraseRight a) | (6,_,_,_,some a,_) => some (.p2EraseMove a)
    | (7,_,some q,_,_,_) => some (.p3Touch q) | (8,_,some q,_,_,_) => some (.p3 q) | (9,_,some q,some d,_,_) => some (.p3Move q d)
    | (10,_,_,_,_,_) => some .p4Start | (11,_,_,_,_,_) => some .p4EraseEmpty | (12,_,_,_,_,_) => some .p4EraseEmptyMove
    | (13,_,_,_,_,some b) => some (.p4GoRight b) | (14,_,_,_,_,some b) => some (.p4EraseTrail b)
    | (15,_,_,_,_,some b) => some (.p4EraseTrailMove b) | (16,_,_,_,_,some b) => some (.p4GoBack b) | (17,_,_,_,_,_) => some .halt
    | _ => none
  have hleft : ∀ x : CompState s₁ s₂, fromT (toT x) = some x := fun x => by cases x <;> rfl
  exact Fintype.ofInjective toT fun x y h => Option.some.inj (by rw [← hleft x, ← hleft y, h])

def compMachine {s₁ s₂ : ℕ} (M₁ : Machine s₁) (M₂ : Machine s₂) :
    TM0.Machine CompSym (CompState s₁ s₂) := fun q x => match q with
  | .p1Touch s => match x with | .blank => some (.p1 s, .write (.cell none)) | _ => some (.p1 s, .write x)
  | .p1 s => let a := compSim x; match M₁ s a with
    | none => some (.p2StepLeft a, .write .here)
    | some (s', .write b) => some (.p1 s', .write (.cell b))
    | some (s', .move d) => some (.p1Move s' d, .write (.cell a))
  | .p1Move s d => some (.p1Touch s, .move d)
  | .p2StepLeft a => some (.p2GoLeft a, .move .left)
  | .p2GoLeft a => match x with | .cell _ => some (.p2GoLeft a, .move .left) | _ => some (.p2EraseRight a, .move .right)
  | .p2EraseRight a => match x with | .cell _ => some (.p2EraseMove a, .write .blank) | _ => some (.p3 0, .write (.cell a))
  | .p2EraseMove a => some (.p2EraseRight a, .move .right)
  | .p3Touch s => match x with | .blank => some (.p3 s, .write (.cell none)) | _ => some (.p3 s, .write x)
  | .p3 s => let a := compSim x; match M₂ s a with
    | none => some (.p4Start, .write (.cell a))
    | some (s', .write b) => some (.p3 s', .write (.cell b))
    | some (s', .move d) => some (.p3Move s' d, .write (.cell a))
  | .p3Move s d => some (.p3Touch s, .move d)
  | .p4Start => match x with
    | .cell (some b) => some (.p4GoRight b, .write .here)
    | .cell none => some (.p4EraseEmptyMove, .write .blank)
    | _ => some (.halt, .write .blank)
  | .p4EraseEmpty => match x with | .cell none => some (.p4EraseEmptyMove, .write .blank) | _ => some (.halt, .write .blank)
  | .p4EraseEmptyMove => some (.p4EraseEmpty, .move .right)
  | .p4GoRight b => match x with | .blank => some (.p4EraseTrail b, .move .left) | _ => some (.p4GoRight b, .move .right)
  | .p4EraseTrail b => match x with
    | .cell none => some (.p4EraseTrailMove b, .write .blank)
    | .cell (some _) => some (.p4GoBack b, .move .left)
    | _ => some (.halt, .write (.cell (some b)))
  | .p4EraseTrailMove b => some (.p4EraseTrail b, .move .left)
  | .p4GoBack b => match x with | .cell (some _) => some (.p4GoBack b, .move .left) | _ => some (.halt, .write (.cell (some b)))
  | .halt => none

def CellTape (T : Tape CompSym) (Llen Rlen : ℕ) : Prop :=
  ∃ (a : Option Bool) (l r : List (Option Bool)),
    T = ⟨.cell a, ListBlank.mk (l.map .cell), ListBlank.mk (r.map .cell)⟩ ∧ l.length ≤ Llen ∧ r.length ≤ Rlen

/-- Unified simulation lemma for both Phase 1 (`M₁`) and Phase 3 (`M₂`). -/
private lemma cellSim_iter {s : ℕ} {Λ' : Type} [Inhabited Λ']
    (M : Machine s) (MC : TM0.Machine CompSym Λ')
    (pTouch pMain : Fin (s + 1) → Λ') (pMove : Fin (s + 1) → Dir → Λ')
    (hTouchBlank : ∀ q, MC (pTouch q) .blank = some (pMain q, .write (.cell none)))
    (hTouchCell : ∀ q a, MC (pTouch q) (.cell a) = some (pMain q, .write (.cell a)))
    (hMainWrite : ∀ q a q' b, M q a = some (q', .write b) → MC (pMain q) (.cell a) = some (pMain q', .write (.cell b)))
    (hMainMove : ∀ q a q' d, M q a = some (q', .move d) → MC (pMain q) (.cell a) = some (pMove q' d, .write (.cell a)))
    (hMove : ∀ q d x, MC (pMove q d) x = some (pTouch q, .move d)) :
    ∀ k (c₁ c₂ : TM0.Cfg (Option Bool) (Fin (s + 1))) (T₁ : Tape CompSym) (Llen Rlen : ℕ),
      (tick M)^[k] (some c₁) = some c₂ → CellTape T₁ Llen Rlen → T₁.map compSim = c₁.Tape →
      ∃ T₂ : Tape CompSym, ReachesIn MC ⟨pMain c₁.q, T₁⟩ ⟨pMain c₂.q, T₂⟩ (3 * k) ∧
        CellTape T₂ (Llen + k) (Rlen + k) ∧ T₂.map compSim = c₂.Tape := by
  intro k; induction k with
  | zero =>
    intro c₁ c₂ T₁ Llen Rlen he hcell hmap
    simp only [Function.iterate_zero_apply, Option.some.injEq] at he; subst he
    exact ⟨T₁, ReachesIn.refl _ _, hcell, hmap⟩
  | succ k ih =>
    intro c₁ c₂ T₁ Llen Rlen he hcell hmap
    rw [Function.iterate_succ_apply] at he
    cases hs : TM0.step M c₁ with
    | none => simp only [tick, Option.bind_some, hs] at he; rw [tick_none_iter] at he; cases he
    | some mid =>
      simp only [tick, Option.bind_some, hs] at he
      rcases c₁ with ⟨q₁, Tap₁⟩; dsimp only at hmap
      rcases hcell with ⟨a, l, r, rfl, hl, hr⟩
      have hhead : Tap₁.head = a := by simpa [compSim] using (congrArg Tape.head hmap).symm
      simp only [TM0.step, Option.map_eq_some_iff] at hs; rcases hs with ⟨⟨q', act⟩, hM, rfl⟩
      rw [hhead] at hM
      cases act with
      | write b =>
        have hs1 : TM0.step MC ⟨pMain q₁, ⟨.cell a, ListBlank.mk (l.map .cell), ListBlank.mk (r.map .cell)⟩⟩ =
            some ⟨pMain q', ⟨.cell b, ListBlank.mk (l.map .cell), ListBlank.mk (r.map .cell)⟩⟩ := by
          simp [TM0.step, hMainWrite q₁ a q' b hM]
        rcases ih ⟨q', Tap₁.write b⟩ c₂ _ (Llen + 1) (Rlen + 1) he ⟨b, l, r, rfl, by omega, by omega⟩
          (by rw [← hmap]; rfl) with ⟨T₂, hreach, hcell₂, hmap₂⟩
        exact ⟨T₂, ((ReachesIn.step hs1).trans hreach).mono (by omega),
          by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcell₂, hmap₂⟩
      | move d =>
        have hs1 : TM0.step MC ⟨pMain q₁, ⟨.cell a, ListBlank.mk (l.map .cell), ListBlank.mk (r.map .cell)⟩⟩ =
            some ⟨pMove q' d, ⟨.cell a, ListBlank.mk (l.map .cell), ListBlank.mk (r.map .cell)⟩⟩ := by
          simp [TM0.step, hMainMove q₁ a q' d hM]
        have hs2 : TM0.step MC ⟨pMove q' d, ⟨.cell a, ListBlank.mk (l.map .cell), ListBlank.mk (r.map .cell)⟩⟩ =
            some ⟨pTouch q', (⟨.cell a, ListBlank.mk (l.map .cell), ListBlank.mk (r.map .cell)⟩ : Tape CompSym).move d⟩ := by
          simp [TM0.step, hMove]
        have hstep3_all : ∃ T', TM0.step MC ⟨pTouch q', (⟨.cell a, ListBlank.mk (l.map .cell), ListBlank.mk (r.map .cell)⟩ : Tape CompSym).move d⟩ =
            some ⟨pMain q', T'⟩ ∧ CellTape T' (Llen + 1) (Rlen + 1) ∧ T'.map compSim = Tap₁.move d := by
          cases d with
          | right =>
            cases r with
            | nil =>
              refine ⟨⟨.cell none, ListBlank.mk ((a :: l).map .cell), ListBlank.mk []⟩,
                by simp [TM0.step, Tape.move, hTouchBlank], ⟨none, a :: l, [], rfl, by simp; omega, by simp⟩,
                by rw [← hmap, ← Tape.map_move]; simp [Tape.move, Tape.map, compSim]⟩
            | cons r₀ r' =>
              refine ⟨⟨.cell r₀, ListBlank.mk ((a :: l).map .cell), ListBlank.mk (r'.map .cell)⟩,
                by simp [TM0.step, Tape.move, hTouchCell], ⟨r₀, a :: l, r', rfl, by simp; omega, by simp at hr; omega⟩,
                by rw [← hmap, ← Tape.map_move]; simp [Tape.move, Tape.map, compSim]⟩
          | left =>
            cases l with
            | nil =>
              refine ⟨⟨.cell none, ListBlank.mk [], ListBlank.mk ((a :: r).map .cell)⟩,
                by simp [TM0.step, Tape.move, hTouchBlank], ⟨none, [], a :: r, rfl, by simp, by simp; omega⟩,
                by rw [← hmap, ← Tape.map_move]; simp [Tape.move, Tape.map, compSim]⟩
            | cons l₀ l' =>
              refine ⟨⟨.cell l₀, ListBlank.mk (l'.map .cell), ListBlank.mk ((a :: r).map .cell)⟩,
                by simp [TM0.step, Tape.move, hTouchCell], ⟨l₀, l', a :: r, rfl, by simp at hl; omega, by simp; omega⟩,
                by rw [← hmap, ← Tape.map_move]; simp [Tape.move, Tape.map, compSim]⟩
        rcases hstep3_all with ⟨T', hs3, hcell', hmap'⟩
        rcases ih ⟨q', Tap₁.move d⟩ c₂ T' (Llen + 1) (Rlen + 1) he hcell' hmap' with ⟨T₂, hreach, hcell₂, hmap₂⟩
        exact ⟨T₂, ((ReachesIn.step hs1).trans (ReachesIn.step hs2) |>.trans (ReachesIn.step hs3) |>.trans hreach).mono (by omega),
          by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcell₂, hmap₂⟩

private lemma p2_erase_loop {s₁ s₂ : ℕ} (M₁ : Machine s₁) (M₂ : Machine s₂) (a : Option Bool) :
    ∀ (xs : List (Option Bool)) (R : ListBlank CompSym),
      (tick (compMachine M₁ M₂))^[2 * xs.length]
        (some ⟨.p2EraseRight a, Tape.mk' (ListBlank.mk []) (ListBlank.append (xs.map .cell) R)⟩) =
        some ⟨.p2EraseRight a, Tape.mk' (ListBlank.mk []) R⟩
  | [], _ => rfl
  | x :: xs, R => by
    have h1 : tick (compMachine M₁ M₂)
        (some ⟨.p2EraseRight a, Tape.mk' (ListBlank.mk []) (ListBlank.append ((x :: xs).map .cell) R)⟩) =
        some ⟨.p2EraseMove a, Tape.mk' (ListBlank.mk []) (ListBlank.append (.blank :: xs.map .cell) R)⟩ := by
      simp [tick, TM0.step, compMachine, ListBlank.append]
    have h2 : tick (compMachine M₁ M₂)
        (some ⟨.p2EraseMove a, Tape.mk' (ListBlank.mk []) (ListBlank.append (.blank :: xs.map .cell) R)⟩) =
        some ⟨.p2EraseRight a, Tape.mk' (ListBlank.mk []) (ListBlank.append (xs.map .cell) R)⟩ := by
      simp [tick, TM0.step, compMachine, ListBlank.append]
    rw [List.length_cons, show 2 * (xs.length + 1) = 2 * xs.length + 1 + 1 by omega,
      Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, p2_erase_loop M₁ M₂ a xs R]

private lemma p2_full {s₁ s₂ : ℕ} (M₁ : Machine s₁) (M₂ : Machine s₂) (a : Option Bool) (l r : List (Option Bool)) :
    ReachesIn (compMachine M₁ M₂)
      ⟨.p2StepLeft a, ⟨.here, ListBlank.mk (l.map .cell), ListBlank.mk (r.map .cell)⟩⟩
      ⟨.p3 0, ⟨.cell a, ListBlank.mk [], ListBlank.mk (r.map .cell)⟩⟩ (3 * l.length + 3) := by
  let R : ListBlank CompSym := (ListBlank.mk (r.map CompSym.cell)).cons CompSym.here
  change ReachesIn (compMachine M₁ M₂) ⟨CompState.p2StepLeft a, Tape.mk' (ListBlank.mk (l.map .cell)) R⟩ _ _
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compMachine, Option.map_some]; subst hM₀
  refine rtrans (t₁ := l.length) (c₂ := ⟨.p2GoLeft a, (Tape.mk' (ListBlank.mk []) (ListBlank.append (l.reverse.map .cell) R)).move .left⟩) (by omega) ⟨(l.reverse.map CompSym.cell).length, by simp, by
    simpa [List.map_reverse, List.reverse_reverse, ListBlank.append_mk] using
      scanLeft (compMachine M₁ M₂) (.p2GoLeft a) (fun | .cell _ => true | _ => false)
        (fun x hx => by cases x <;> simp [compMachine] at hx ⊢) (l.reverse.map .cell)
        (by intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl) (ListBlank.mk []) R⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compMachine, Tape.move_left_mk', Tape.mk'_head, ListBlank.head_cons, ListBlank.head_mk, List.headI_nil, compSym_default_eq_blank, Option.map_some, Tape.move_right_mk', ListBlank.tail_mk, List.tail_nil, listBlank_cons_blank_empty, ListBlank.tail_cons]; subst hM₀
  refine rtrans (t₁ := 2 * l.length) (by omega) ⟨2 * l.reverse.length, by simp, p2_erase_loop M₁ M₂ a l.reverse R⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compMachine, R, ListBlank.head_cons, Option.map_some, ListBlank.tail_cons, Tape.mk']; subst hM₀
  exact (ReachesIn.refl _ _).mono (by omega)

private lemma listBlank_eq_map_some_iff {xs : List (Option Bool)} {out : Word}
    (h : ListBlank.mk xs = ListBlank.mk (out.map some)) :
    ∃ m, xs = out.map some ++ List.replicate m none := by
  rcases Quotient.exact' h with ⟨m, hm⟩ | ⟨m, hm⟩
  · cases m with
    | zero => exact ⟨0, by simpa using hm.symm⟩
    | succ m =>
      exfalso
      have hlen : (out.map some).length = xs.length + (m + 1) := by rw [hm]; simp
      have h1 : (out.map some)[xs.length + m]'(by omega) =
          (xs ++ List.replicate (m + 1) none)[xs.length + m]'(by simp) := by congr 1
      rw [List.getElem_append_right (by omega), List.getElem_replicate] at h1; simp at h1
  · exact ⟨m, hm⟩

private lemma p4_erase_empty_loop {s₁ s₂ : ℕ} (M₁ : Machine s₁) (M₂ : Machine s₂) :
    ∀ m (L : ListBlank CompSym), ∃ L', ReachesIn (compMachine M₁ M₂)
      ⟨.p4EraseEmpty, Tape.mk' L (ListBlank.mk (List.replicate m (.cell none)))⟩
      ⟨.halt, Tape.mk' L' (ListBlank.mk [])⟩ (2 * m + 1)
  | 0, L => ⟨L, ReachesIn.step (by simp [TM0.step, compMachine])⟩
  | m + 1, L => by
    rcases p4_erase_empty_loop M₁ M₂ m (L.cons .blank) with ⟨L', h3⟩
    refine ⟨L', ?_⟩
    refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compMachine, List.replicate_succ, Tape.mk'_head, ListBlank.head_mk, List.headI_cons, Option.map_some, Tape.write_mk', ListBlank.tail_mk, List.tail_cons, ListBlank.cons_mk]; subst hM₀
    refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compMachine, Tape.move_right_mk', ListBlank.head_mk, List.headI_cons, ListBlank.tail_mk, List.tail_cons, Option.map_some]; subst hM₀
    exact h3.mono (by omega)

private lemma p4_erase_trail_loop {s₁ s₂ : ℕ} (M₁ : Machine s₁) (M₂ : Machine s₂) (b : Bool) :
    ∀ m (L : ListBlank CompSym), (tick (compMachine M₁ M₂))^[2 * m]
      (some ⟨.p4EraseTrail b, (Tape.mk' (ListBlank.append (List.replicate m (.cell none)) L) (ListBlank.mk [])).move .left⟩) =
      some ⟨.p4EraseTrail b, (Tape.mk' L (ListBlank.mk [])).move .left⟩
  | 0, _ => rfl
  | m + 1, L => by
    have h1 : tick (compMachine M₁ M₂)
        (some ⟨.p4EraseTrail b, (Tape.mk' (ListBlank.append (List.replicate (m + 1) (.cell none)) L) (ListBlank.mk [])).move .left⟩) =
        some ⟨.p4EraseTrailMove b, Tape.mk' (ListBlank.append (List.replicate m (.cell none)) L) (ListBlank.mk [.blank])⟩ := by
      simp [tick, TM0.step, compMachine, List.replicate_succ, ListBlank.append]
    have h2 : tick (compMachine M₁ M₂)
        (some ⟨.p4EraseTrailMove b, Tape.mk' (ListBlank.append (List.replicate m (.cell none)) L) (ListBlank.mk [.blank])⟩) =
        some ⟨.p4EraseTrail b, (Tape.mk' (ListBlank.append (List.replicate m (.cell none)) L) (ListBlank.mk [])).move .left⟩ := by
      simp [tick, TM0.step, compMachine]
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2,
      p4_erase_trail_loop M₁ M₂ b m L]

private lemma p4_full {s₁ s₂ : ℕ} (M₁ : Machine s₁) (M₂ : Machine s₂) (out : Word) (m : ℕ) (L : ListBlank CompSym) :
    ∃ L', ReachesIn (compMachine M₁ M₂)
      ⟨.p4Start, Tape.mk' L (ListBlank.mk (out.map compSpec.embed ++ List.replicate m (.cell none)))⟩
      ⟨.halt, Tape.mk' L' (ListBlank.mk (out.map compSpec.embed))⟩ (3 * (out.length + m) + 5) := by
  cases out with
  | nil =>
    cases m with
    | zero => exact ⟨L, (ReachesIn.step (by simp [TM0.step, compMachine])).mono (by omega)⟩
    | succ m =>
      rcases p4_erase_empty_loop M₁ M₂ m (L.cons .blank) with ⟨L', h3⟩
      refine ⟨L', ?_⟩
      refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compMachine, List.map_nil, List.nil_append, List.replicate_succ, Tape.mk'_head, ListBlank.head_mk, List.headI_cons, Option.map_some, Tape.write_mk', ListBlank.tail_mk, List.tail_cons, ListBlank.cons_mk]; subst hM₀
      refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compMachine, Tape.move_right_mk', ListBlank.head_mk, List.headI_cons, ListBlank.tail_mk, List.tail_cons, Option.map_some]; subst hM₀
      exact h3.mono (by simp; omega)
  | cons b out' =>
    let rest := out'.map compSpec.embed
    let full := .here :: rest ++ List.replicate m (.cell none)
    let Lpre := ListBlank.append rest.reverse (L.cons .here)
    have hfull_nb : ∀ x ∈ full, (match x with | .blank => false | _ => true) = true := by
      intro x hx; simp only [full, rest, List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate] at hx
      rcases hx with (rfl | ⟨_, _, rfl⟩) | ⟨_, rfl⟩ <;> rfl
    have hrev : ListBlank.append full.reverse L = ListBlank.append (List.replicate m (.cell none)) Lpre := by
      simp [full, Lpre, List.reverse_append, List.reverse_replicate, ListBlank.append_assoc]
    have hflen : full.length = out'.length + m + 1 := by simp [full, rest]
    have hblen : (b :: out').length = out'.length + 1 := rfl
    refine ⟨L, ?_⟩
    refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compMachine, compSpec, List.map_cons, List.cons_append, Tape.mk'_head, ListBlank.head_mk, List.headI_cons, Option.map_some, Tape.write_mk', ListBlank.tail_mk, List.tail_cons, ListBlank.cons_mk]; subst hM₀
    have hgo : ReachesIn (compMachine M₁ M₂)
        ⟨.p4GoRight b, Tape.mk' L (ListBlank.mk (.here :: (List.map (fun b => CompSym.cell (some b)) out' ++ List.replicate m (.cell none))))⟩
        ⟨.p4GoRight b, Tape.mk' (ListBlank.append full.reverse L) (ListBlank.mk [])⟩ full.length :=
      ⟨full.length, le_rfl, by
        have hfeq : CompSym.here :: (List.map (fun b => CompSym.cell (some b)) out' ++ List.replicate m (.cell none)) = full := rfl
        rw [hfeq]
        simpa only [ListBlank.append_mk, List.append_nil] using scanRight (compMachine M₁ M₂) (.p4GoRight b)
          (fun | .blank => false | _ => true) (fun x hx => by cases x <;> simp [compMachine] at hx ⊢) full hfull_nb L (ListBlank.mk [])⟩
    refine rtrans (t₁ := full.length) (by omega) hgo ?_
    refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compMachine, Tape.mk'_head, ListBlank.head_mk, List.headI_nil, compSym_default_eq_blank, Option.map_some]; subst hM₀
    refine rtrans (t₁ := 2 * m) (c₂ := ⟨.p4EraseTrail b, (Tape.mk' Lpre (ListBlank.mk [])).move .left⟩) (by omega) ⟨2 * m, le_rfl, by rw [hrev]; exact p4_erase_trail_loop M₁ M₂ b m Lpre⟩ ?_
    cases hrev_out : out'.reverse with
    | nil =>
      have hout' : out' = [] := by simpa using congrArg List.reverse hrev_out
      subst hout'
      refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compMachine, Lpre, rest, List.map_nil, List.reverse_nil, ListBlank.append, Tape.move_left_mk', Tape.mk'_head, ListBlank.head_cons, ListBlank.tail_cons, Tape.write_mk', ListBlank.cons_mk]; subst hM₀
      exact (ReachesIn.refl _ _).mono (by omega)
    | cons c cs =>
      have hout'_eq : out' = cs.reverse ++ [c] := by simpa using congrArg List.reverse hrev_out
      have hcs : cs.length + 1 = out'.length := by rw [hout'_eq]; simp
      rw [show Lpre = (ListBlank.append ((cs.reverse.map compSpec.embed).reverse) (L.cons .here)).cons (compSpec.embed c) by
        simp [Lpre, rest, hout'_eq, List.reverse_append, ListBlank.append]]
      refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compMachine, compSpec, Tape.move_left_mk', Tape.mk'_head, ListBlank.head_cons, ListBlank.tail_cons, ListBlank.cons_mk]; subst hM₀
      refine rtrans (t₁ := cs.length) (c₂ := ⟨.p4GoBack b, (Tape.mk' (L.cons .here) (ListBlank.mk (out'.map compSpec.embed))).move .left⟩) (by omega) ⟨(cs.reverse.map compSpec.embed).length, by simp, by
        simpa [hout'_eq, compSpec, ListBlank.append_mk, List.map_append] using scanLeft (compMachine M₁ M₂) (.p4GoBack b)
          (fun | .cell (some _) => true | _ => false) (fun x hx => by rcases x with _ | (_ | _) | _ <;> simp [compMachine] at hx ⊢)
          (cs.reverse.map compSpec.embed) (by intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl)
          (L.cons .here) (ListBlank.mk [compSpec.embed c])⟩ ?_
      refine rstep (by omega) fun _ hM₀ => ?_; simp only [TM0.step, compMachine, compSpec, Tape.move_left_mk', Tape.mk'_head, ListBlank.head_cons, ListBlank.tail_cons, Tape.write_mk', ListBlank.cons_mk]; subst hM₀
      simpa [compSpec] using (ReachesIn.refl _ _).mono (by omega)

theorem polyTransduces_comp {ι : Type} {f g h : ι → Word}
    (h1 : PolyTransduces f g) (h2 : PolyTransduces g h) : PolyTransduces f h := by
  rcases h1 with ⟨s₁, M₁, c₁, k₁, hrun₁⟩; rcases h2 with ⟨s₂, M₂, c₂, k₂, hrun₂⟩
  let C := 3 + 9 * (c₁ + 2) ^ (k₂ + 1) + 6 * c₂ * (c₁ + 2) ^ (k₂ + 1) + 14
  let K := (k₁ + 1) * (k₂ + 1)
  apply compile_finTM0 compSpec (compMachine M₁ M₂) C K
  intro i
  rcases hrun₁ i with ⟨z₁, ⟨⟨⟨steps₁, hev₁⟩, hle₁⟩⟩, hhalt₁, hout₁⟩
  rcases hrun₂ i with ⟨z₂, ⟨⟨⟨steps₂, hev₂⟩, hle₂⟩⟩, hhalt₂, hout₂⟩
  dsimp only at hle₁ hle₂
  have hg_le : (g i).length ≤ (f i).length + c₁ * ((f i).length + 1) ^ k₁ :=
    outputsWithin_length_le ⟨z₁, ⟨⟨⟨steps₁, hev₁⟩, hle₁⟩⟩, hhalt₁, hout₁⟩
  have hinit_cell : ∃ T₀ : Tape CompSym,
      ReachesIn (compMachine M₁ M₂) (TM0.init ((f i).map compSpec.embed)) ⟨.p1 0, T₀⟩ 1 ∧
      CellTape T₀ 0 (f i).length ∧ T₀.map compSim = (TM0.init ((f i).map some) : TM0.Cfg (Option Bool) (Fin (s₁ + 1))).Tape := by
    cases hf : f i with
    | nil =>
      exact ⟨⟨.cell none, ListBlank.mk [], ListBlank.mk []⟩,
        ReachesIn.step (by simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', TM0.step, compMachine]),
        ⟨none, [], [], rfl, le_rfl, le_rfl⟩, by simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', Tape.map, compSim]⟩
    | cons b bs =>
      exact ⟨⟨.cell (some b), ListBlank.mk [], ListBlank.mk ((bs.map some).map .cell)⟩,
        ReachesIn.step (by simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', TM0.step, compMachine, compSpec, List.map_map, Function.comp_def]),
        ⟨some b, [], bs.map some, rfl, le_rfl, by simp⟩,
        by simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', Tape.map, compSim, List.map_map, Function.comp_def]⟩
  rcases hinit_cell with ⟨T₀, hreach0, hcell0, hmap0⟩
  rcases cellSim_iter M₁ (compMachine M₁ M₂) CompState.p1Touch CompState.p1 CompState.p1Move
      (fun _ => rfl) (fun _ _ => rfl) (fun q a q' b hm => by simp [compMachine, compSim, hm])
      (fun q a q' d hm => by simp [compMachine, compSim, hm]) (fun _ _ _ => rfl)
      steps₁ (TM0.init ((f i).map some)) z₁ T₀ 0 (f i).length hev₁ hcell0 hmap0 with ⟨T₁, hreach1, hcell1, hmap1⟩
  rcases hcell1 with ⟨a₁, l₁, r₁, rfl, hl₁, hr₁⟩
  have hM₁_none : M₁ z₁.q a₁ = none := by
    simp only [TM0.step, Option.map_eq_none_iff] at hhalt₁
    rwa [show z₁.Tape.head = a₁ by simpa [compSim] using (congrArg Tape.head hmap1).symm] at hhalt₁
  have h12 : TM0.step (compMachine M₁ M₂)
      ⟨.p1 z₁.q, ⟨.cell a₁, ListBlank.mk (l₁.map .cell), ListBlank.mk (r₁.map .cell)⟩⟩ =
      some ⟨.p2StepLeft a₁, ⟨.here, ListBlank.mk (l₁.map .cell), ListBlank.mk (r₁.map .cell)⟩⟩ := by
    simp [TM0.step, compMachine, compSim, hM₁_none]
  have hmap2 : (⟨.cell a₁, ListBlank.mk [], ListBlank.mk (r₁.map .cell)⟩ : Tape CompSym).map compSim =
      (TM0.init ((g i).map some) : TM0.Cfg (Option Bool) (Fin (s₂ + 1))).Tape := by
    have hright1 : (⟨.cell a₁, ListBlank.mk (l₁.map .cell), ListBlank.mk (r₁.map .cell)⟩ : Tape CompSym).right₀.map compSim =
        ListBlank.mk ((g i).map some) := by rw [← hout₁, ← hmap1]; simp [Tape.right₀, Tape.map]
    simp only [Tape.right₀, ListBlank.map_cons, ListBlank.map_mk, List.map_map, Function.comp_def, compSim] at hright1
    have hr_eq : ListBlank.mk (a₁ :: r₁) = ListBlank.mk ((g i).map some) := by simpa [ListBlank.cons_mk] using hright1
    have hhd_eq := congrArg ListBlank.head hr_eq; have htl_eq := congrArg ListBlank.tail hr_eq
    simp only [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', Tape.map, compSim, ListBlank.map_mk, List.map_map, Function.comp_def, List.map_nil]
    simp only [ListBlank.head_mk, ListBlank.tail_mk, List.headI_cons, List.tail_cons] at hhd_eq htl_eq
    cases hgi : g i with
    | nil => rw [hgi] at hhd_eq htl_eq; simp only [List.map_nil, List.headI_nil, List.tail_nil, option_default_eq_none] at hhd_eq htl_eq; simp [hhd_eq, htl_eq]
    | cons b bs => rw [hgi] at hhd_eq htl_eq; simp only [List.map_cons, List.headI_cons, List.tail_cons] at hhd_eq htl_eq; simp [hhd_eq, htl_eq]
  rcases cellSim_iter M₂ (compMachine M₁ M₂) CompState.p3Touch CompState.p3 CompState.p3Move
      (fun _ => rfl) (fun _ _ => rfl) (fun q a q' b hm => by simp [compMachine, compSim, hm])
      (fun q a q' d hm => by simp [compMachine, compSim, hm]) (fun _ _ _ => rfl)
      steps₂ (TM0.init ((g i).map some)) z₂ _ 0 ((f i).length + steps₁) hev₂ ⟨a₁, [], r₁, rfl, le_rfl, hr₁⟩ hmap2 with
    ⟨T₂, hreach3, hcell3, hmap3⟩
  rcases hcell3 with ⟨a₂, l₂, r₂, rfl, hl₂, hr₂⟩
  have hM₂_none : M₂ z₂.q a₂ = none := by
    simp only [TM0.step, Option.map_eq_none_iff] at hhalt₂
    rwa [show z₂.Tape.head = a₂ by simpa [compSim] using (congrArg Tape.head hmap3).symm] at hhalt₂
  have h34 : TM0.step (compMachine M₁ M₂)
      ⟨.p3 z₂.q, ⟨.cell a₂, ListBlank.mk (l₂.map .cell), ListBlank.mk (r₂.map .cell)⟩⟩ =
      some ⟨.p4Start, ⟨.cell a₂, ListBlank.mk (l₂.map .cell), ListBlank.mk (r₂.map .cell)⟩⟩ := by
    simp [TM0.step, compMachine, compSim, hM₂_none]
  have hright2 : ListBlank.mk (a₂ :: r₂) = ListBlank.mk ((h i).map some) := by
    have h1 := congrArg Tape.right₀ hmap3; rw [hout₂] at h1
    simpa [Tape.right₀, Tape.map, compSim, ListBlank.map_mk, List.map_map, Function.comp_def, ListBlank.cons_mk] using h1
  rcases listBlank_eq_map_some_iff hright2 with ⟨m, hm_eq⟩
  have hm_bound : (h i).length + m ≤ (f i).length + steps₁ + steps₂ + 1 := by
    have hlen := congrArg List.length hm_eq
    simp only [List.length_cons, List.length_append, List.length_map, List.length_replicate] at hlen; omega
  have hT₂_eq : (⟨.cell a₂, ListBlank.mk (l₂.map .cell), ListBlank.mk (r₂.map .cell)⟩ : Tape CompSym) =
      Tape.mk' (ListBlank.mk (l₂.map .cell)) (ListBlank.mk ((h i).map compSpec.embed ++ List.replicate m (.cell none))) := by
    let Tcur : Tape CompSym := ⟨CompSym.cell a₂, ListBlank.mk (l₂.map CompSym.cell), ListBlank.mk (r₂.map CompSym.cell)⟩
    have hr₀ : Tcur.right₀ = ListBlank.mk ((h i).map compSpec.embed ++ List.replicate m (CompSym.cell none)) := by
      rw [← show (a₂ :: r₂).map CompSym.cell = (h i).map compSpec.embed ++ List.replicate m (CompSym.cell none) by
        rw [hm_eq, List.map_append, List.map_map, List.map_replicate]; rfl]; rfl
    change Tcur = Tape.mk' Tcur.left _; rw [← hr₀, Tape.mk'_left_right₀]
  rcases p4_full M₁ M₂ (h i) m (ListBlank.mk (l₂.map .cell)) with ⟨L', hreach4⟩
  rw [← hT₂_eq] at hreach4
  refine ⟨⟨.halt, Tape.mk' L' (ListBlank.mk ((h i).map compSpec.embed))⟩, ?_, rfl, by simp⟩
  have htot := hreach0.trans hreach1 |>.trans (ReachesIn.step h12) |>.trans (p2_full M₁ M₂ a₁ l₁ r₁)
    |>.trans hreach3 |>.trans (ReachesIn.step h34) |>.trans hreach4
  refine htot.mono ?_
  let n := (f i).length
  have hP1 : n + 1 ≤ (n + 1) ^ (k₁ + 1) := by simpa using Nat.le_self_pow (Nat.succ_ne_zero k₁) (n + 1)
  have hPk1 : (n + 1) ^ k₁ ≤ (n + 1) ^ (k₁ + 1) := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ k₁)
  have hsteps₁_b : steps₁ ≤ c₁ * (n + 1) ^ (k₁ + 1) := le_trans hle₁ (Nat.mul_le_mul_left c₁ hPk1)
  have hg1_b : (g i).length + 1 ≤ (c₁ + 1) * (n + 1) ^ (k₁ + 1) := by
    calc (g i).length + 1 ≤ (n + 1) + c₁ * (n + 1) ^ k₁ := by dsimp only [n]; omega
      _ ≤ (n + 1) ^ (k₁ + 1) + c₁ * (n + 1) ^ (k₁ + 1) := Nat.add_le_add hP1 (Nat.mul_le_mul_left c₁ hPk1)
      _ = (c₁ + 1) * (n + 1) ^ (k₁ + 1) := by ring
  have hsteps₂_b : steps₂ ≤ c₂ * (c₁ + 1) ^ k₂ * (n + 1) ^ K := by
    have h1 : ((g i).length + 1) ^ k₂ ≤ ((c₁ + 1) * (n + 1) ^ (k₁ + 1)) ^ k₂ := Nat.pow_le_pow_left hg1_b k₂
    rw [Nat.mul_pow, ← Nat.pow_mul] at h1
    have hpow_le : (n + 1) ^ ((k₁ + 1) * k₂) ≤ (n + 1) ^ K :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.mul_le_mul_left (k₁ + 1) (Nat.le_succ k₂))
    calc steps₂ ≤ c₂ * ((g i).length + 1) ^ k₂ := hle₂
      _ ≤ c₂ * ((c₁ + 1) ^ k₂ * (n + 1) ^ ((k₁ + 1) * k₂)) := Nat.mul_le_mul_left c₂ h1
      _ ≤ c₂ * ((c₁ + 1) ^ k₂ * (n + 1) ^ K) := Nat.mul_le_mul_left c₂ (Nat.mul_le_mul_left _ hpow_le)
      _ = c₂ * (c₁ + 1) ^ k₂ * (n + 1) ^ K := by ring
  have hP_K : (n + 1) ^ (k₁ + 1) ≤ (n + 1) ^ K := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_mul_of_pos_right _ (Nat.succ_pos k₂))
  have hc_pow : (c₁ + 1) ^ k₂ ≤ (c₁ + 2) ^ (k₂ + 1) :=
    le_trans (Nat.pow_le_pow_left (Nat.le_succ _) k₂) (Nat.pow_le_pow_right (by omega) (Nat.le_succ k₂))
  have hc1_le : c₁ + 1 ≤ (c₁ + 2) ^ (k₂ + 1) := le_trans (by omega : c₁ + 1 ≤ c₁ + 2) (Nat.le_self_pow (Nat.succ_ne_zero k₂) (c₁ + 2))
  have h1_le_K : 1 ≤ (n + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hsteps₁_K : steps₁ ≤ (c₁ + 2) ^ (k₂ + 1) * (n + 1) ^ K := le_trans hsteps₁_b (Nat.mul_le_mul (by omega) hP_K)
  have hsteps₂_K : steps₂ ≤ c₂ * (c₁ + 2) ^ (k₂ + 1) * (n + 1) ^ K := le_trans hsteps₂_b (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c₂ hc_pow))
  have hn_K : n ≤ (n + 1) ^ K := le_trans (Nat.le_succ n) (le_trans hP1 hP_K)
  have htot_le : 1 + 3 * steps₁ + 1 + (3 * l₁.length + 3) + 3 * steps₂ + 1 + (3 * ((h i).length + m) + 5) ≤
      3 * n + 9 * steps₁ + 6 * steps₂ + 14 := by dsimp only [n]; omega
  calc 1 + 3 * steps₁ + 1 + (3 * l₁.length + 3) + 3 * steps₂ + 1 + (3 * ((h i).length + m) + 5)
      ≤ 3 * n + 9 * steps₁ + 6 * steps₂ + 14 := htot_le
    _ ≤ 3 * (n + 1) ^ K + 9 * (c₁ + 2) ^ (k₂ + 1) * (n + 1) ^ K +
        6 * c₂ * (c₁ + 2) ^ (k₂ + 1) * (n + 1) ^ K + 14 * (n + 1) ^ K :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 hn_K)
          (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 9 hsteps₁_K))
          (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 6 hsteps₂_K))
          (by simpa using Nat.mul_le_mul_left 14 h1_le_K)
    _ = C * (n + 1) ^ K := by simp only [C]; ring

end PolyTransducesComp

end PEqualBQP.Outside.L_child_1f5a763ae99035ce9f9acf81397eac6c087df6a3c86128773b27db4f3a5fe0b5

theorem PEqualBQP.Outside.L_child_1f5a763ae99035ce9f9acf81397eac6c087df6a3c86128773b27db4f3a5fe0b5 :
    ∀ (x1 : Type) (x2 x3 : x1 → PEqualBQP.UniformLanguages.Word) (x4 : x1 → ℕ),
      PEqualBQP.UniformLanguages.PolyTransduces x2 x3 →
      (PEqualBQP.UniformLanguages.PolyTransduces x3 fun (x6 : x1) => PEqualBQP.UniformLanguages.field (x4 x6)) →
      PEqualBQP.UniformLanguages.PolyTransduces x2 fun (x7 : x1) => PEqualBQP.UniformLanguages.field (x4 x7) :=
  fun _ _ _ _ h1 h2 =>
    PEqualBQP.Outside.L_child_1f5a763ae99035ce9f9acf81397eac6c087df6a3c86128773b27db4f3a5fe0b5.polyTransduces_comp h1 h2
