import PEqualBQP.Defs

open PEqualBQP.UniformLanguages Turing

namespace PEqualBQP.Outside.L_child_1d61bc8f3594c053f06b8632e19a12ca174677da4c9e7c976231e17596665900

abbrev Cfg (s : ℕ) := TM0.Cfg (Option Bool) (Fin (s+1))

variable {s : ℕ}

abbrev tick (M : Machine s) (a : Option (Cfg s)) := a.bind (TM0.step M)

def raiseQ (q : Fin (s+1)) : Fin (s+5+1) := ⟨q.val+5, by omega⟩

def liftCfg (x : Cfg s) : Cfg (s+5) := ⟨raiseQ x.q, x.Tape⟩

-- State 0 clears the flag. State 1 starts the given machine on the clean suffix.
-- States 2 and 3 erase all remaining bits and write true. State 4 halts.
def branch (M : Machine s) : Machine (s+5) := fun q a =>
  if h : q.val < 5 then
    match q.val with
    | 0 => if a = some false then some (⟨1, by omega⟩, .write none)
           else some (⟨2, by omega⟩, .write none)
    | 1 => some (raiseQ (0 : Fin (s+1)), .move .right)
    | 2 => some (⟨3, by omega⟩, .move .right)
    | 3 => if a.isSome then some (⟨2, by omega⟩, .write none)
           else some (⟨4, by omega⟩, .write (some true))
    | _ => none
  else (M ⟨q.val - 5, by omega⟩ a).map (fun p => (raiseQ p.1, p.2))

theorem branch_step (M : Machine s) (q : Fin (s+1)) (a : Option Bool) :
    branch M (raiseQ q) a = (M q a).map (fun p => (raiseQ p.1, p.2)) := by
  have h : ¬ (raiseQ q).val < 5 := by simp only [raiseQ]; omega
  simp only [branch, dite_eq_right h]
  have e : (⟨(raiseQ q).val - 5,by simp only [raiseQ]; omega⟩ : Fin (s+1)) = q := by
    apply Fin.ext
    simp only [raiseQ]
    omega
  rw [e]

theorem step_lift (M : Machine s) (z : Cfg s) :
    TM0.step (branch M) (liftCfg z) = (TM0.step M z).map liftCfg := by
  simp only [TM0.step, liftCfg, branch_step]
  cases M z.q z.Tape.head with
  | none => rfl
  | some p => rcases p with ⟨j,act⟩; cases act <;> rfl

theorem iter_lift (M : Machine s) (a : Option (Cfg s)) (k : ℕ) :
    (tick (branch M))^[k] (a.map liftCfg) = ((tick M)^[k] a).map liftCfg := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    cases (tick M)^[k] a with
    | none => rfl
    | some z => exact step_lift M z

-- Moving off a cleared first cell leaves a completely blank left half.
theorem cleared (x : Word) :
    (Tape.mk₁ (none :: x.map some)).move .right = Tape.mk₁ (x.map some) := by
  have h : ListBlank.mk ([] : List (Option Bool)) = ListBlank.mk [none] :=
    Quotient.sound (show BlankRel ([] : List (Option Bool)) [none] from Or.inl ⟨1, rfl⟩)
  change Tape.mk' (ListBlank.mk [none]) (ListBlank.mk (x.map some)) = _
  rw [← h]
  rfl

theorem enter_false (M : Machine s) (x : Word) :
    (tick (branch M))^[2] (some (TM0.init ((false :: x).map some))) =
      some (liftCfg (TM0.init (x.map some) : Cfg s)) := by
  change some (⟨raiseQ (0 : Fin (s+1)),
    (Tape.mk₁ (none :: x.map some)).move .right⟩ : Cfg (s+5)) = _
  rw [cleared]
  rfl

def sweep (s : ℕ) (x : Word) : Cfg (s+5) :=
  ⟨⟨3, by omega⟩, Tape.mk₁ (x.map some)⟩

def done (s : ℕ) : Cfg (s+5) :=
  ⟨⟨4, by omega⟩, Tape.mk₁ [some true]⟩

theorem enter_true (M : Machine s) (x : Word) :
    (tick (branch M))^[2] (some (TM0.init ((true :: x).map some))) = some (sweep s x) := by
  change some (⟨⟨3, by omega⟩,
    (Tape.mk₁ (none :: x.map some)).move .right⟩ : Cfg (s+5)) = _
  rw [cleared]
  rfl

theorem erase (M : Machine s) (x : Word) :
    (tick (branch M))^[2*x.length+1] (some (sweep s x)) = some (done s) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    have h : (tick (branch M))^[2] (some (sweep s (b::x))) = some (sweep s x) := by
      change some (⟨⟨3, by omega⟩,
        (Tape.mk₁ (none :: x.map some)).move .right⟩ : Cfg (s+5)) = _
      rw [cleared]
      rfl
    rw [List.length_cons, show 2*(x.length+1)+1 = 2*x.length+1+2 by omega,
        Function.iterate_add_apply, h, ih]

theorem on_true (M : Machine s) (x : Word) (t : ℕ) (hb : 2*x.length+3 ≤ t) :
    OutputsWithin (branch M) (true::x) [true] t := by
  refine ⟨done s, ⟨⟨⟨2*x.length+3, ?_⟩, hb⟩⟩, rfl, rfl⟩
  change (tick (branch M))^[2*x.length+1+2] (some (TM0.init ((true :: x).map some))) = _
  rw [Function.iterate_add_apply, enter_true, erase]

theorem on_false (M : Machine s) (x y : Word) (k t : ℕ)
    (h : OutputsWithin M x y k) (hb : k+2 ≤ t) :
    OutputsWithin (branch M) (false::x) y t := by
  obtain ⟨z, ⟨⟨⟨i,hi⟩,hk⟩⟩, halted, out⟩ := h
  change i ≤ k at hk
  change (tick M)^[i] (some (TM0.init (x.map some))) = some z at hi
  refine ⟨liftCfg z, ⟨⟨⟨i+2, ?_⟩, show i+2 ≤ t by omega⟩⟩, ?_, out⟩
  · change (tick (branch M))^[i+2] (some (TM0.init ((false::x).map some))) = _
    rw [Function.iterate_add_apply, enter_false]
    have e := iter_lift M (some (TM0.init (x.map some))) i
    rw [hi] at e
    exact e
  · rw [step_lift, halted]
    rfl

theorem clock (n c k : ℕ) :
    2*n+3 ≤ (c+2)*(n+2)^(max k 1) ∧ c*(n+1)^k+2 ≤ (c+2)*(n+2)^(max k 1) := by
  let B := (n+2)^(max k 1)
  have hp : 0 < n+2 := by omega
  have h₁ : n+2 ≤ B := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp (le_max_right k 1)
  have h₂ : (n+1)^k ≤ B :=
    (Nat.pow_le_pow_left (by omega : n+1 ≤ n+2) k).trans
      (Nat.pow_le_pow_right hp (le_max_left k 1))
  have h₃ := Nat.mul_le_mul_left c h₂
  dsimp only [B] at h₃
  rw [Nat.add_mul]
  omega

end PEqualBQP.Outside.L_child_1d61bc8f3594c053f06b8632e19a12ca174677da4c9e7c976231e17596665900

open PEqualBQP.Outside.L_child_1d61bc8f3594c053f06b8632e19a12ca174677da4c9e7c976231e17596665900

theorem PEqualBQP.Outside.L_child_1d61bc8f3594c053f06b8632e19a12ca174677da4c9e7c976231e17596665900 :
    ∀ (x1 : PEqualBQP.UniformLanguages.Word → Bool),
      (PEqualBQP.UniformLanguages.PolyTransduces id fun (x2 : PEqualBQP.UniformLanguages.Word) =>
        [x1 x2]) → PEqualBQP.UniformLanguages.PolyTransduces
        (fun (x3 : Bool × PEqualBQP.UniformLanguages.Word) => x3.1 :: x3.2)
        fun (x3 : Bool × PEqualBQP.UniformLanguages.Word) => [x3.1 || x1 x3.2] := by
  rintro f ⟨s, M, c, k, h⟩
  refine ⟨s+5, branch M, c+2, max k 1, ?_⟩
  rintro ⟨b,x⟩
  obtain ⟨ht,hf⟩ := clock x.length c k
  cases b with
  | false => exact on_false M x [f x] (c*(x.length+1)^k) _ (h x) hf
  | true => exact on_true M x _ ht
