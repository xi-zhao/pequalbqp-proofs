import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_end_41

open PEqualBQP.UniformLanguages
open Turing

abbrev Cfg (s : ℕ) := TM0.Cfg (Option Bool) (Fin (s + 1))

/-- One evaluation step as an `EvalsToInTime`. -/
def one {σ : Type} (f : σ → Option σ) (a b : σ) (h : f a = some b) :
    StateTransition.EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simpa [flip] using h⟩, le_refl 1⟩

def mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : StateTransition.EvalsToInTime f a b m) (hm : m ≤ m') :
    StateTransition.EvalsToInTime f a b m' :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hm⟩

/-- The patched machine. States `0..m` scan, `m+1` halts, `m+2..2m+1` rewind,
`2m+2+q` is state `q` of `M`. -/
def patch {s : ℕ} (M : Machine s) (w : Word) (ans : Bool) : Machine (s + 2 * w.length + 2) :=
  fun q a =>
    if hq : q.val ≤ w.length then
      if a = w[q.val]? then
        if q.val < w.length then some (⟨q.val + 1, by omega⟩, .move .right)
        else some (⟨w.length + 1, by omega⟩, .write (some ans))
      else some (⟨2 * w.length + 2 - q.val, by omega⟩, .write a)
    else if q.val = w.length + 1 then none
    else if hq2 : q.val < 2 * w.length + 2 then some (⟨q.val + 1, by omega⟩, .move .left)
    else (M ⟨q.val - (2 * w.length + 2), by omega⟩ a).map
      fun p => (⟨p.1.val + (2 * w.length + 2), by have := p.1.isLt; omega⟩, p.2)

def liftC {s : ℕ} (m : ℕ) (z : Cfg s) : Cfg (s + 2 * m + 2) :=
  ⟨⟨z.q.val + (2 * m + 2), by omega⟩, z.Tape⟩

theorem lift_step {s : ℕ} (M : Machine s) (w : Word) (ans : Bool) (z : Cfg s) :
    TM0.step (patch M w ans) (liftC w.length z) = (TM0.step M z).map (liftC w.length) := by
  rcases z with ⟨q, T⟩
  have hq : (⟨q.val + (2 * w.length + 2) - (2 * w.length + 2), by omega⟩ : Fin (s + 1)) = q :=
    Fin.ext (by simp)
  have h1 : ¬ (q.val + (2 * w.length + 2) ≤ w.length) := by omega
  have h2 : ¬ (q.val + (2 * w.length + 2) = w.length + 1) := by omega
  have h3 : ¬ (q.val + (2 * w.length + 2) < 2 * w.length + 2) := by omega
  simp only [TM0.step, liftC, patch, h1, h2, h3, dite_false, if_false, hq]
  cases M q T.head with
  | none => rfl
  | some p =>
    rcases p with ⟨q', act⟩
    cases act <;> rfl

theorem lift_iter {s : ℕ} (M : Machine s) (w : Word) (ans : Bool) :
    ∀ (n : ℕ) (a : Cfg s) (b : Option (Cfg s)),
      (flip Option.bind (TM0.step M))^[n] (some a) = b →
      (flip Option.bind (TM0.step (patch M w ans)))^[n] (some (liftC w.length a)) =
        b.map (liftC w.length)
  | 0, a, b, h => by
    simp only [Function.iterate_zero, id] at h ⊢
    rw [← h]; rfl
  | n + 1, a, b, h => by
    rw [Function.iterate_succ_apply] at h ⊢
    have e1 : flip Option.bind (TM0.step (patch M w ans)) (some (liftC w.length a)) =
        (TM0.step M a).map (liftC w.length) := by
      simp only [flip, Option.bind_some]; exact lift_step M w ans a
    rw [e1]
    have e2 : flip Option.bind (TM0.step M) (some a) = TM0.step M a := by
      simp [flip]
    rw [e2] at h
    cases hs : TM0.step M a with
    | none =>
      rw [hs] at h
      have hnone : ∀ (σ : Type) (f : σ → Option σ) (m : ℕ),
          (flip Option.bind f)^[m] none = none := by
        intro σ f m
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply]; simpa [flip] using ihm
      rw [hnone] at h
      rw [Option.map_none, hnone, ← h]; rfl
    | some mid =>
      rw [hs] at h
      exact lift_iter M w ans n mid b h

theorem getI_map_some (x : Word) (i : ℕ) : (x.map some).getI i = x[i]? := by
  induction x generalizing i with
  | nil => simp [List.getI]; rfl
  | cons a x ih =>
    cases i with
    | zero => simp [List.getI]
    | succ i => simpa [List.getI] using ih i

theorem nth_init (x : Word) (i : ℕ) :
    (Tape.mk₁ (x.map some)).nth (i : ℤ) = x[i]? := by
  simp [Tape.mk₁, Tape.mk₂, getI_map_some]

theorem iter_right_nth (T : Tape (Option Bool)) (n : ℕ) (i : ℤ) :
    ((Tape.move Dir.right)^[n] T).nth i = T.nth (i + n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Tape.move_right_nth, ih]
    congr 1; push_cast; ring

theorem left_right_cancel (T : Tape (Option Bool)) (n : ℕ) :
    (Tape.move Dir.left)^[n] ((Tape.move Dir.right)^[n] T) = T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', Tape.move_right_left, ih]

section
variable {s : ℕ} (M : Machine s) (w : Word) (ans : Bool)

abbrev PS := s + 2 * w.length + 2

def chk (i : ℕ) (hi : i ≤ w.length) : Fin (PS (s := s) w + 1) := ⟨i, by simp [PS]; omega⟩

theorem scan (x : Word) (T : Tape (Option Bool)) :
    ∀ i (hi : i ≤ w.length), (∀ j < i, x[j]? = w[j]?) → T = Tape.mk₁ (x.map some) →
      Nonempty (StateTransition.EvalsToInTime (TM0.step (patch M w ans))
        (⟨chk w 0 (Nat.zero_le _), T⟩ : Cfg (PS (s := s) w))
        (some ⟨chk w i hi, (Tape.move Dir.right)^[i] T⟩) i)
  | 0, hi, _, _ => ⟨StateTransition.EvalsToInTime.refl _ _⟩
  | i + 1, hi, hj, hT => by
    obtain ⟨h1⟩ := scan x T i (by omega) (fun j hj' => hj j (by omega)) hT
    refine ⟨mono (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h1 (one _ _ _ ?_)) (by omega)⟩
    have hhead : ((Tape.move Dir.right)^[i] T).head = w[i]? := by
      rw [Tape.move_right_n_head, hT, nth_init]; exact hj i (by omega)
    have h1 : i ≤ w.length := by omega
    have h2 : i < w.length := by omega
    simp only [TM0.step, patch, chk, h1, h2, hhead, dite_true, if_true, Option.map_some]
    simp [Function.iterate_succ_apply']

theorem rewind (T : Tape (Option Bool)) :
    ∀ j (hj : j ≤ w.length),
      Nonempty (StateTransition.EvalsToInTime (TM0.step (patch M w ans))
        (⟨⟨2 * w.length + 2 - j, by simp [PS]; omega⟩, T⟩ : Cfg (PS (s := s) w))
        (some ⟨⟨2 * w.length + 2, by simp [PS]⟩, (Tape.move Dir.left)^[j] T⟩) j)
  | 0, _ => ⟨StateTransition.EvalsToInTime.refl _ _⟩
  | j + 1, hj => by
    obtain ⟨h1⟩ := rewind (T.move Dir.left) j (by omega)
    refine ⟨mono (StateTransition.EvalsToInTime.trans _ 1 j _
      (⟨⟨2 * w.length + 2 - j, by simp [PS]; omega⟩, T.move Dir.left⟩ : Cfg (PS (s := s) w))
      _ (one _ _ _ ?_) ?_) (by omega)⟩
    · have h1 : ¬ (2 * w.length + 2 - (j + 1) ≤ w.length) := by omega
      have h2 : ¬ (2 * w.length + 2 - (j + 1) = w.length + 1) := by omega
      have h3 : 2 * w.length + 2 - (j + 1) < 2 * w.length + 2 := by omega
      simp only [TM0.step, patch, h1, h2, h3, dite_false, if_false, dite_true, Option.map_some]
      congr 2
      ext; simp; omega
    · simpa [Function.iterate_succ_apply] using h1

end

theorem time_le (c k n a : ℕ) (t : ℕ) (ht : t ≤ c * (n + 1) ^ k) :
    a + t ≤ (c + a) * (n + 1) ^ k := by
  have hpos : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos _)
  nlinarith

theorem outputs_mono {s : ℕ} {M : Machine s} {x out : Word} {t t' : ℕ}
    (h : OutputsWithin M x out t) (ht : t ≤ t') : OutputsWithin M x out t' := by
  obtain ⟨z, ⟨h1⟩, h2, h3⟩ := h
  exact ⟨z, ⟨mono h1 ht⟩, h2, h3⟩

theorem init_eq {s : ℕ} (w x : Word) :
    (TM0.init (x.map some) : Cfg (PS (s := s) w)) = ⟨chk w 0 (Nat.zero_le _), Tape.mk₁ (x.map some)⟩ :=
  rfl

theorem run_match {s : ℕ} (M : Machine s) (x : Word) (ans : Bool) :
    OutputsWithin (patch M x ans) x [ans] (x.length + 1) := by
  obtain ⟨h1⟩ := scan M x ans x (Tape.mk₁ (x.map some)) x.length le_rfl (fun j _ => rfl) rfl
  let T := (Tape.move Dir.right)^[x.length] (Tape.mk₁ (x.map some))
  have hhead : T.head = x[x.length]? := by
    simp only [T]; rw [Tape.move_right_n_head, nth_init]
  have hnone : x[x.length]? = none := by simp
  let z : Cfg (PS (s := s) x) := ⟨⟨x.length + 1, by simp [PS]; omega⟩, T.write (some ans)⟩
  have hs : TM0.step (patch M x ans) ⟨chk x x.length le_rfl, T⟩ = some z := by
    have e1 : x.length ≤ x.length := le_rfl
    have e2 : ¬ x.length < x.length := lt_irrefl _
    simp only [TM0.step, patch, chk, e1, e2, hhead, dite_true, if_true, if_false, Option.map_some, z]
  refine ⟨z, ⟨?_⟩, ?_, ?_⟩
  · rw [init_eq]
    exact mono (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h1 (one _ _ _ hs)) (by omega)
  · have e1 : ¬ (x.length + 1 ≤ x.length) := by omega
    simp only [TM0.step, patch, z, e1, dite_false, if_true, Option.map_none]
  · apply ListBlank.ext
    intro n
    rw [Tape.right₀_nth, Tape.write_nth]
    rcases n with _ | n
    · simp
    · have hn : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [if_neg hn]
      simp only [T]
      rw [iter_right_nth]
      have : ((n + 1 : ℕ) : ℤ) + (x.length : ℕ) = ((n + 1 + x.length : ℕ) : ℤ) := by push_cast; ring
      rw [this, nth_init]
      simp [List.getI]; rfl

theorem exists_mismatch (x w : Word) (hx : x ≠ w) : ∃ i, i ≤ w.length ∧ x[i]? ≠ w[i]? := by
  by_contra hc
  push_neg at hc
  apply hx
  apply List.ext_getElem?
  intro n
  by_cases hn : n ≤ w.length
  · exact hc n hn
  · have hw : w[n]? = none := by simp; omega
    have hxm : x[w.length]? = none := by rw [hc _ le_rfl]; simp
    have : x.length ≤ w.length := by simpa using hxm
    rw [hw]; simp; omega

theorem run_mismatch {s : ℕ} (M : Machine s) (w : Word) (ans : Bool) (x : Word) (hx : x ≠ w)
    (b : Bool) (t : ℕ) (hM : OutputsWithin M x [b] t) :
    OutputsWithin (patch M w ans) x [b] (2 * w.length + 1 + t) := by
  classical
  have hex := exists_mismatch x w hx
  let i := Nat.find hex
  have hi : i ≤ w.length ∧ x[i]? ≠ w[i]? := Nat.find_spec hex
  have hlt : ∀ j < i, x[j]? = w[j]? := by
    intro j hj
    have := Nat.find_min hex hj
    push_neg at this
    exact this (by omega)
  let T0 := Tape.mk₁ (x.map some)
  obtain ⟨h1⟩ := scan M w ans x T0 i hi.1 hlt rfl
  let T := (Tape.move Dir.right)^[i] T0
  have hhead : T.head = x[i]? := by
    simp only [T]; rw [Tape.move_right_n_head, nth_init]
  have hs : TM0.step (patch M w ans) ⟨chk w i hi.1, T⟩ =
      some ⟨⟨2 * w.length + 2 - i, by simp [PS]; omega⟩, T⟩ := by
    have e1 : i ≤ w.length := hi.1
    have e2 : ¬ (x[i]? = w[i]?) := hi.2
    simp only [TM0.step, patch, chk, e1, hhead, e2, dite_true, if_false, Option.map_some]
    have : Tape.write x[i]? T = T := by rw [← hhead]; exact Tape.write_self T
    rw [this]
  obtain ⟨h2⟩ := rewind M w ans T i hi.1
  have hback : (Tape.move Dir.left)^[i] T = T0 := left_right_cancel T0 i
  obtain ⟨z, ⟨⟨⟨n, hn⟩, hle⟩⟩, hhalt, hright⟩ := hM
  have h3 := lift_iter M w ans n (TM0.init (x.map some)) (some z) hn
  have e : liftC w.length (TM0.init (x.map some) : Cfg s) =
      (⟨⟨2 * w.length + 2, by simp [PS]⟩, T0⟩ : Cfg (PS (s := s) w)) := by
    simp only [liftC, TM0.init, T0]
    congr 1
    ext
    simp
  refine ⟨liftC w.length z, ⟨?_⟩, ?_, hright⟩
  · have h3' : StateTransition.EvalsToInTime (TM0.step (patch M w ans))
        (⟨⟨2 * w.length + 2, by simp [PS]⟩, T0⟩ : Cfg (PS (s := s) w)) (some (liftC w.length z)) t :=
      ⟨⟨n, by rw [← e]; exact h3⟩, hle⟩
    rw [hback] at h2
    rw [init_eq]
    exact mono (StateTransition.EvalsToInTime.trans _ _ _ _ _ _
      (StateTransition.EvalsToInTime.trans _ _ _ _ _ _
        (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h1 (one _ _ _ hs)) h2) h3') (by omega)
  · rw [lift_step, hhalt]; rfl


theorem patch_P (L : DecisionLanguage) (hL : L ∈ P) (w : Word) (L' : DecisionLanguage)
    (h : ∀ x, x ≠ w → (x ∈ L' ↔ x ∈ L)) : L' ∈ P := by
  classical
  obtain ⟨f, ⟨s, M, c, k, hrun⟩, hmem⟩ := hL
  let ans : Bool := decide (w ∈ L')
  let g : Word → Bool := fun x => if x = w then ans else f x
  refine ⟨g, ⟨PS (s := s) w, patch M w ans, c + (2 * w.length + 3), k, fun x => ?_⟩, fun x => ?_⟩
  · by_cases hx : x = w
    · subst hx
      have := run_match M x ans
      simp only [g, if_pos rfl]
      exact outputs_mono this (by
        have hpos : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos _)
        simp only [id]
        nlinarith)
    · have := run_mismatch M w ans x hx (f x) _ (hrun x)
      simp only [g, if_neg hx]
      exact outputs_mono this (by
        have hpos : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos _)
        simp only [id]
        nlinarith)
  · by_cases hx : x = w
    · subst hx; simp [g, ans]
    · simp only [g, if_neg hx]; rw [h x hx]; exact hmem x

end PEqualBQP.Outside.L_end_41

theorem PEqualBQP.Outside.L_end_41 : ∀ L₁ L₂ : PEqualBQP.UniformLanguages.DecisionLanguage, L₁ ∈ PEqualBQP.UniformLanguages.P → Set.Finite (((L₁ \ L₂) ⊔ (L₂ \ L₁) : PEqualBQP.UniformLanguages.DecisionLanguage) : Set PEqualBQP.UniformLanguages.Word) → L₂ ∈ PEqualBQP.UniformLanguages.P := by
  intro L₁ L₂ h1 hfin
  classical
  have key : ∀ S : Set PEqualBQP.UniformLanguages.Word, S.Finite →
      ∀ L' : PEqualBQP.UniformLanguages.DecisionLanguage,
        (∀ x, x ∉ S → (x ∈ L' ↔ x ∈ L₁)) → L' ∈ PEqualBQP.UniformLanguages.P := by
    intro S hS
    induction S, hS using Set.Finite.induction_on with
    | empty =>
      intro L' hL'
      have : L' = L₁ := Set.ext (fun x => hL' x (Set.notMem_empty x))
      subst this; exact h1
    | @insert a S ha hS ih =>
      intro L' hL'
      let L'' : PEqualBQP.UniformLanguages.DecisionLanguage :=
        (show Set PEqualBQP.UniformLanguages.Word from {x | if x = a then x ∈ L₁ else x ∈ L'})
      have hL'' : L'' ∈ PEqualBQP.UniformLanguages.P := by
        apply ih L''
        intro x hx
        by_cases hxa : x = a
        · subst hxa
          show (if x = x then x ∈ L₁ else x ∈ L') ↔ x ∈ L₁
          simp
        · show (if x = a then x ∈ L₁ else x ∈ L') ↔ x ∈ L₁
          rw [if_neg hxa]
          exact hL' x (by simp [hxa, hx])
      refine PEqualBQP.Outside.L_end_41.patch_P L'' hL'' a L' (fun x hxa => ?_)
      show x ∈ L' ↔ (if x = a then x ∈ L₁ else x ∈ L')
      rw [if_neg hxa]
  apply key _ hfin L₂
  intro x hx
  have h' : ¬ ((x ∈ L₁ ∧ x ∉ L₂) ∨ (x ∈ L₂ ∧ x ∉ L₁)) := hx
  tauto
