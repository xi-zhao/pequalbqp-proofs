import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_child_e35226a47f26169a87d6f05cadbcf65cfc19d5f0aaea3cd2b5339bbacac2a069

open PEqualBQP.UniformLanguages Turing

private abbrev Cfg (s : ℕ) := TM0.Cfg (Option Bool) (Fin (s+1))
private abbrev tick {s : ℕ} (M : Machine s) (u : Option (Cfg s)) := u.bind (TM0.step M)

-- States 0 to 5 read the first bit, enter a copy of the machine, or restore the bit.
-- The two copies of the original transition table preserve the bit in finite control.
private abbrev Label (s : ℕ) := Fin (2*s+7+1)
private def enter (s : ℕ) (b : Bool) : Label s := if b then ⟨2,by omega⟩ else ⟨1,by omega⟩
private def store (s : ℕ) (b : Bool) : Label s := if b then ⟨4,by omega⟩ else ⟨3,by omega⟩
private def halt (s : ℕ) : Label s := ⟨5,by omega⟩
private def lift {s : ℕ} (b : Bool) (q : Fin (s+1)) : Label s :=
  if b then ⟨s+7+q.val,by omega⟩ else ⟨6+q.val,by omega⟩
private def liftCfg {s : ℕ} (b : Bool) (u : Cfg s) : Cfg (2*s+7) := ⟨lift b u.q,u.Tape⟩

private def copy {s : ℕ} (M : Machine s) (b : Bool) (q : Fin (s+1)) (a : Option Bool) :
    Option (Label s × TM0.Stmt (Option Bool)) :=
  match M q a with
  | none => some (store s b, .move .left)
  | some (q',act) => some (lift b q', act)

private def machine {s : ℕ} (M : Machine s) : Machine (2*s+7) := fun q a =>
  if h : q.val < 6 then
    match q.val with
    | 0 => some (enter s (a.getD false),.write none)
    | 1 => some (lift false (0:Fin (s+1)),.move .right)
    | 2 => some (lift true (0:Fin (s+1)),.move .right)
    | 3 => some (halt s,.write (some false))
    | 4 => some (halt s,.write (some true))
    | _ => none
  else if k : q.val < s+7 then copy M false ⟨q.val-6,by omega⟩ a
  else copy M true ⟨q.val-(s+7),by omega⟩ a

private theorem on_copy {s : ℕ} (M : Machine s) (b : Bool) (q : Fin (s+1)) (a : Option Bool) :
    machine M (lift b q) a = copy M b q a := by
  cases b with
  | false =>
    have h : ¬ (lift false q).val < 6 := by simp [lift]
    have k : (lift false q).val < s+7 := by simp [lift]; omega
    simp only [machine,dite_eq_right h,dite_eq_left k]
    congr 1
    apply Fin.ext
    simp [lift]
  | true =>
    have h : ¬ (lift true q).val < 6 := by simp [lift]; omega
    have k : ¬ (lift true q).val < s+7 := by simp [lift]
    simp only [machine,dite_eq_right h,dite_eq_right k]
    congr 1
    apply Fin.ext
    simp [lift]

private theorem simulate {s : ℕ} (M : Machine s) (b : Bool) (x y : Cfg s) (k : ℕ)
    (he : (tick M)^[k] (some x) = some y) :
    (tick (machine M))^[k] (some (liftCfg b x)) = some (liftCfg b y) := by
  induction k generalizing y with
  | zero =>
    simp only [Function.iterate_zero_apply,Option.some.injEq] at he ⊢
    rw [he]
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at he ⊢
    cases hw : (tick M)^[k] (some x) with
    | none =>
      rw [hw] at he
      change (none : Option (Cfg s)) = some y at he
      cases he
    | some z =>
      rw [hw] at he
      rw [ih z hw]
      change TM0.step M z = some y at he
      simp only [TM0.step,Option.map_eq_some_iff] at he
      rcases he with ⟨⟨j,u⟩,hh,rfl⟩
      change (machine M (lift b z.q) z.Tape.head).map _ = _
      rw [on_copy,copy,hh]
      cases u <;> rfl

-- Erasing the head then moving right recreates the initial tape of the tail.
-- On the empty word both the original head and the next cell are blank.
private theorem tail_tape (x : Word) :
    ((Tape.mk₁ (x.map some)).write none).move .right = Tape.mk₁ (x.tail.map some) := by
  have hb : ListBlank.mk ([none] : List (Option Bool)) = ListBlank.mk [] :=
    ListBlank.cons_head_tail (ListBlank.mk [])
  cases x with
  | nil =>
    change Tape.mk' (ListBlank.mk [none]) (ListBlank.mk []) = Tape.mk' (ListBlank.mk []) _
    rw [hb]
    rfl
  | cons b y =>
    change Tape.mk' (ListBlank.mk [none]) (ListBlank.mk (y.map some)) = Tape.mk' (ListBlank.mk []) _
    rw [hb]
    rfl

private theorem start {s : ℕ} (M : Machine s) (x : Word) :
    (tick (machine M))^[2] (some (TM0.init (x.map some))) =
      some (liftCfg (x.headD false) (TM0.init (x.tail.map some) : Cfg s)) := by
  have e : (tick (machine M))^[2] (some (TM0.init (x.map some))) =
      some (⟨lift (x.headD false) (0:Fin (s+1)),
        ((Tape.mk₁ (x.map some)).write none).move .right⟩ : Cfg (2*s+7)) := by
    cases x with
    | nil => rfl
    | cons b y => cases b <;> rfl
  rw [e,tail_tape]
  rfl

private def result {s : ℕ} (b : Bool) (z : Cfg s) : Cfg (2*s+7) :=
  ⟨halt s, (z.Tape.move .left).write (some b)⟩

private theorem finish {s : ℕ} (M : Machine s) (b : Bool) (z : Cfg s)
    (h : TM0.step M z = none) :
    (tick (machine M))^[2] (some (liftCfg b z)) = some (result b z) := by
  have hm : M z.q z.Tape.head = none := by simpa only [TM0.step,Option.map_eq_none_iff] using h
  have h1 : tick (machine M) (some (liftCfg b z)) =
      some (⟨store s b,z.Tape.move .left⟩ : Cfg (2*s+7)) := by
    change (machine M (lift b z.q) z.Tape.head).map _ = _
    rw [on_copy,copy,hm]
    rfl
  rw [Function.iterate_succ_apply,h1]
  cases b <;> rfl

private theorem preserve (f : Word → Word) (h : PolyTransduces id f) :
    PolyTransduces id (fun x => x.headD false :: f x.tail) := by
  obtain ⟨s,M,c,d,hr⟩ := h
  refine ⟨2*s+7,machine M,c+4,d,fun x => ?_⟩
  obtain ⟨z,⟨⟨⟨k,he⟩,hk⟩⟩,hh,hout⟩ := hr x.tail
  change k ≤ c*(x.tail.length+1)^d at hk
  have h1 : x.tail.length+1 ≤ x.length+1 := by rw [List.length_tail]; omega
  have h2 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h1 d)
  have h3 : 1 ≤ (x.length+1)^d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have ht : 2+(k+2) ≤ (c+4)*(x.length+1)^d := by rw [Nat.add_mul]; omega
  let b := x.headD false
  have run := simulate M b (TM0.init (x.tail.map some)) z k he
  refine ⟨result b z,⟨⟨⟨2+(k+2),?_⟩,ht⟩⟩,rfl,?_⟩
  · change (tick (machine M))^[2+(k+2)] (some (TM0.init (x.map some))) = some (result b z)
    rw [Function.iterate_add_apply,Function.iterate_add_apply _ k 2,start,run,finish M b z hh]
  · change z.Tape.right₀.cons (some b) = _
    rw [hout]
    rfl

end PEqualBQP.Outside.L_child_e35226a47f26169a87d6f05cadbcf65cfc19d5f0aaea3cd2b5339bbacac2a069

theorem PEqualBQP.Outside.L_child_e35226a47f26169a87d6f05cadbcf65cfc19d5f0aaea3cd2b5339bbacac2a069 :
    ∀ (x1 : PEqualBQP.UniformLanguages.Word → Bool), (PEqualBQP.UniformLanguages.PolyTransduces id fun (x2 : PEqualBQP.UniformLanguages.Word) => [x1 x2]) → PEqualBQP.UniformLanguages.PolyTransduces id fun (x3 : PEqualBQP.UniformLanguages.Word) => [List.headD x3 Bool.false, x1 (List.tail x3)] := by
  intro f h
  exact PEqualBQP.Outside.L_child_e35226a47f26169a87d6f05cadbcf65cfc19d5f0aaea3cd2b5339bbacac2a069.preserve (fun x => [f x]) h
