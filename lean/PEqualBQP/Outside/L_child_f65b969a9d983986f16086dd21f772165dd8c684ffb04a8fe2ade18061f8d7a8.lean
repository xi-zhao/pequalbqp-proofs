import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_child_f65b969a9d983986f16086dd21f772165dd8c684ffb04a8fe2ade18061f8d7a8
namespace CleanBounds

open PEqualBQP.UniformLanguages Turing

abbrev Cfg (s : ℕ) := TM0.Cfg (Option Bool) (Fin (s + 1))
abbrev tick {s : ℕ} (M : Machine s) (v : Option (Cfg s)) := v.bind (TM0.step M)

def clearFrom (T : Tape (Option Bool)) (n : ℕ) : Prop :=
  ∀ i : ℕ, n ≤ i → T.nth (i : ℤ) = none

theorem advance {s : ℕ} (M : Machine s) (u v : Cfg s) (n : ℕ)
    (h : TM0.step M u = some v) (hc : clearFrom u.Tape n) :
    clearFrom v.Tape (n + 1) := by
  simp only [TM0.step, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨r, act⟩, hm, rfl⟩
  intro i hi
  cases act with
  | write a =>
    change (u.Tape.write a).nth (i : ℤ) = none
    rw [Tape.write_nth, ite_eq_right (by omega)]
    exact hc i (by omega)
  | move d =>
    change (u.Tape.move d).nth (i : ℤ) = none
    cases d with
    | left =>
      rw [Tape.move_left_nth, show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega]
      exact hc _ (by omega)
    | right =>
      rw [Tape.move_right_nth, show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by omega]
      exact hc _ (by omega)

theorem blank_region {s : ℕ} (M : Machine s) (w : Word) (k : ℕ) (z : Cfg s)
    (h : (tick M)^[k] (some (TM0.init (w.map some))) = some z) :
    clearFrom z.Tape (w.length + k) := by
  induction k generalizing z with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst z
    intro i hi
    change (Tape.mk' (ListBlank.mk []) (ListBlank.mk (w.map some))).nth (i : ℤ) = none
    rw [Tape.mk'_nth_nat, ListBlank.nth_mk]
    exact List.getI_eq_default _ (by simpa using hi)
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    cases ht : (tick M)^[k] (some (TM0.init (w.map some))) with
    | none =>
      rw [ht] at h
      change (none : Option (Cfg s)) = some z at h
      cases h
    | some u =>
      rw [ht] at h
      exact advance M u z (w.length + k) h (ih u ht)

theorem output_bound {s : ℕ} (M : Machine s) (w v : Word) (t : ℕ)
    (h : OutputsWithin M w v t) : v.length ≤ w.length + t := by
  rcases h with ⟨z, ⟨⟨⟨k, he⟩, hle⟩⟩, _, hr⟩
  change k ≤ t at hle
  by_contra! hgt
  have hm : w.length + t < (v.map some).length := by simpa using hgt
  have hb := blank_region M w k z he (w.length + t) (by omega)
  rw [← Tape.right₀_nth, hr, ListBlank.nth_mk, List.getI_eq_getElem _ hm,
      List.getElem_map] at hb
  cases hb

theorem bump (n c k : ℕ) : n + c * (n + 1)^k + 1 ≤ (c + 1) * (n + 1)^(k+1) := by
  have hp : 1 ≤ (n + 1)^k := Nat.one_le_pow _ _ (by omega)
  have h1 : (n + 1)^k ≤ (n + 1)^(k + 1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h2 : n + 1 ≤ (n + 1)^(k + 1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ hp
  have h3 := Nat.mul_le_mul_left c h1
  rw [Nat.add_mul, one_mul]
  omega

end CleanBounds

namespace CleanBind

open PEqualBQP.UniformLanguages Turing

abbrev Cfg (s : ℕ) := TM0.Cfg (Option Bool) (Fin (s+1))
abbrev tick {s : ℕ} (M : Machine s) (v : Option (Cfg s)) := v.bind (TM0.step M)
def inl {s : ℕ} (r : ℕ) (q : Fin (s+1)) : Fin (s+r+1+1) := ⟨q.val,by omega⟩
def inr (s : ℕ) {r : ℕ} (q : Fin (r+1)) : Fin (s+r+1+1) := ⟨s+1+q.val,by omega⟩
def liftCfg {a b : ℕ} (f : Fin (a+1) → Fin (b+1)) (z : Cfg a) : Cfg b := ⟨f z.q,z.Tape⟩

def join {s r : ℕ} (M : Machine s) (N : Machine r) : Machine (s+r+1) := fun q a =>
  if h : q.val < s+1 then
    match M ⟨q.val,h⟩ a with
    | some (j,u) => some (inl r j,u)
    | none => some (inr s (0 : Fin (r+1)), .write a)
  else (N ⟨q.val - (s+1),by omega⟩ a).map (fun ju => (inr s ju.1,ju.2))

theorem sim {a b : ℕ} (M : Machine a) (P : Machine b) (f : Fin (a+1) → Fin (b+1))
    (h : ∀ q c j u, M q c = some (j,u) → P (f q) c = some (f j,u))
    (x y : Cfg a) (k : ℕ) (he : (tick M)^[k] (some x) = some y) :
    (tick P)^[k] (some (liftCfg f x)) = some (liftCfg f y) := by
  induction k generalizing y with
  | zero =>
    simp only [Function.iterate_zero_apply,Option.some.injEq] at he ⊢
    rw [he]
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at he ⊢
    cases hw : (tick M)^[k] (some x) with
    | none => rw [hw] at he; change (none : Option (Cfg a)) = some y at he; cases he
    | some z =>
      rw [hw] at he
      rw [ih z hw]
      change TM0.step M z = some y at he
      simp only [TM0.step,Option.map_eq_some_iff] at he
      rcases he with ⟨⟨j,u⟩,hh,rfl⟩
      change (P (f z.q) z.Tape.head).map _ = _
      rw [h _ _ _ _ hh]
      cases u <;> rfl

theorem left_sim {s r : ℕ} (M : Machine s) (N : Machine r) (q c j u)
    (h : M q c = some (j,u)) : join M N (inl r q) c = some (inl r j,u) := by
  simp [join,inl,q.isLt,h]

theorem right_step {s r : ℕ} (M : Machine s) (N : Machine r) (q : Fin (r+1)) (c) :
    join M N (inr s q) c = (N q c).map (fun ju => (inr s ju.1,ju.2)) := by
  have ha : ¬ (inr s q).val < s+1 := by simp only [inr]; omega
  simp only [join,dite_eq_right ha]
  have hq : (⟨(inr s q).val - (s+1),by simp only [inr]; omega⟩ : Fin (r+1)) = q := by
    apply Fin.ext
    simp only [inr]
    omega
  rw [hq]

def Clean {s : ℕ} (M : Machine s) (x y : Word) (t : ℕ) : Prop :=
  ∃ (k : ℕ) (z : Cfg s), k ≤ t ∧ (tick M)^[k] (some (TM0.init (x.map some))) = some z ∧
    TM0.step M z = none ∧ z.Tape = Tape.mk₁ (y.map some)

theorem transport {s r : ℕ} (M : Machine s) (N : Machine r) (x y : Word) (i j t l : ℕ)
    (h : Clean M x y i) (v : Cfg r) (hl : l ≤ j)
    (hr : (tick N)^[l] (some (TM0.init (y.map some))) = some v)
    (hn : TM0.step N v = none) (ht : j+(i+1) ≤ t) :
    ∃ k, k ≤ t ∧ (tick (join M N))^[k] (some (TM0.init (x.map some))) =
      some (liftCfg (inr s) v) ∧ TM0.step (join M N) (liftCfg (inr s) v) = none := by
  obtain ⟨k,u,hk,he,hh,hy⟩ := h
  have h1 := sim M (join M N) (inl r) (left_sim M N) _ _ _ he
  have h2 : tick (join M N) (some (liftCfg (inl r) u)) =
      some (liftCfg (inr s) (TM0.init (y.map some) : Cfg r)) := by
    have hu : M u.q u.Tape.head = none := by
      simpa only [TM0.step,Option.map_eq_none_iff] using hh
    have hw : join M N (inl r u.q) u.Tape.head =
        some (inr s (0:Fin (r+1)),.write u.Tape.head) := by
      simp [join,inl,u.q.isLt,hu]
    change (join M N (inl r u.q) u.Tape.head).map _ = _
    rw [hw]
    change some (⟨inr s (0:Fin (r+1)),u.Tape.write u.Tape.head⟩ : Cfg (s+r+1)) = _
    rw [Tape.write_self,hy]
    rfl
  have h3 := sim N (join M N) (inr s) (by
    intro q c a d hstep
    rw [right_step, hstep]
    rfl) (TM0.init (y.map some)) v l hr
  have htime : l+(k+1) ≤ t := by omega
  refine ⟨l+(k+1),htime,?_,?_⟩
  · change (tick (join M N))^[l+(k+1)] (some (liftCfg (inl r) (TM0.init (x.map some) : Cfg s))) = _
    rw [Function.iterate_add_apply,Function.iterate_succ_apply' _ k,h1,h2,h3]
  · have hnv : N v.q v.Tape.head = none := by
      simpa only [TM0.step,Option.map_eq_none_iff] using hn
    change (join M N (inr s v.q) v.Tape.head).map _ = none
    rw [right_step,hnv]
    rfl

theorem bind {s r : ℕ} (M : Machine s) (N : Machine r) (x y z : Word) (i j t : ℕ)
    (h : Clean M x y i) (g : OutputsWithin N y z j) (ht : j+(i+1) ≤ t) :
    OutputsWithin (join M N) x z t := by
  obtain ⟨v,⟨⟨⟨l,hr⟩,hl⟩⟩,hn,hz⟩ := g
  change l ≤ j at hl
  obtain ⟨k,hk,he,hh⟩ := transport M N x y i j t l h v hl hr hn ht
  exact ⟨liftCfg (inr s) v,⟨⟨⟨k,he⟩,hk⟩⟩,hh,hz⟩

theorem bind_clean {s r : ℕ} (M : Machine s) (N : Machine r) (x y z : Word) (i j t : ℕ)
    (h : Clean M x y i) (g : Clean N y z j) (ht : j+(i+1) ≤ t) :
    Clean (join M N) x z t := by
  obtain ⟨l,v,hl,hr,hn,hz⟩ := g
  obtain ⟨k,hk,he,hh⟩ := transport M N x y i j t l h v hl hr hn ht
  exact ⟨k,liftCfg (inr s) v,hk,he,hh,hz⟩

def PolyClean {ι : Type} (x y : ι → Word) : Prop :=
  ∃ (s : ℕ) (M : Machine s) (a p : ℕ), ∀ i, Clean M (x i) (y i) (a*((x i).length + 1)^p)

theorem forget {s : ℕ} {M : Machine s} {x y : Word} {t : ℕ} (h : Clean M x y t) :
    OutputsWithin M x y t := by
  obtain ⟨k,u,hk,he,hh,hy⟩ := h
  refine ⟨u,⟨⟨⟨k,he⟩,hk⟩⟩,hh,?_⟩
  rw [hy]
  exact Tape.mk'_right₀ _ _

theorem clock {s : ℕ} {M : Machine s} {x y : Word} (a p b q : ℕ)
    (h : Clean M x y (a*(x.length+1)^p)) :
    b*(y.length+1)^q + (a*(x.length+1)^p + 1) ≤
      ((a+1)+b*(a+1)^q)*(x.length+1)^(p+(p+1)*q) := by
  let u := x.length + 1
  have hu : 1 ≤ u := Nat.succ_pos _
  have ha : y.length + 1 ≤ (a+1)*u^(p+1) :=
    le_trans (Nat.succ_le_succ (CleanBounds.output_bound M _ _ _ (forget h)))
      (CleanBounds.bump _ a p)
  have hM : a*u^p + 1 ≤ (a+1) * u^(p + (p+1)*q) := by
    calc
      _ ≤ (a+1)*u^p := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_left (Nat.one_le_pow _ _ hu) _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (Nat.le_add_right _ _))
  have hN : b*(y.length+1)^q ≤ (b*(a+1)^q) * u^(p + (p+1)*q) := by
    calc
      _ ≤ b*((a+1)*u^(p+1))^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
      _ = (b*(a+1)^q) * u^((p+1)*q) := by rw [mul_pow, pow_mul, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (Nat.le_add_left _ _))
  rw [Nat.add_mul,Nat.add_comm _ (a * _ + 1)]
  exact Nat.add_le_add hM hN

theorem compose {ι : Type} {x y z : ι → Word} (h : PolyClean x y) (g : PolyTransduces y z) :
    PolyTransduces x z := by
  obtain ⟨s,M,a,p,run⟩ := h
  obtain ⟨r,N,b,q,run'⟩ := g
  refine ⟨s+r+1, join M N, (a+1)+b*(a+1)^q, p+(p+1)*q, fun i => ?_⟩
  exact bind M N _ _ _ _ _ _ (run i) (run' i) (clock a p b q (run i))

theorem compose_clean {ι : Type} {x y z : ι → Word} (h : PolyClean x y) (g : PolyClean y z) :
    PolyClean x z := by
  obtain ⟨s,M,a,p,run⟩ := h
  obtain ⟨r,N,b,q,run'⟩ := g
  refine ⟨s+r+1, join M N, (a+1)+b*(a+1)^q, p+(p+1)*q, fun i => ?_⟩
  exact bind_clean M N _ _ _ _ _ _ (run i) (run' i) (clock a p b q (run i))

end CleanBind
namespace UnaryGenerator
open PEqualBQP.UniformLanguages Turing
abbrev Store := Tape (Option Bool)
def right (l r : Word) : Store := Tape.mk₂ (l.map some) (r.map some)
def left (l r : Word) : Store :=
  ⟨(ListBlank.mk (l.map some)).head, (ListBlank.mk (l.map some)).tail, ListBlank.mk (r.map some)⟩

theorem turn_left (l r : Word) : (right l r).move .left = left l r := by
  simp only [right, left, Tape.mk₂, Tape.move, Tape.mk', ListBlank.cons_head_tail]

theorem turn_right (l r : Word) : (left l r).move .right = right l r := by
  rw [← turn_left, Tape.move_left_right]

end UnaryGenerator

namespace PairCodec

open PEqualBQP.UniformLanguages Turing

def pack (x : Word) : Word := x.flatMap (fun b => [true,b])

theorem pack_length (x : Word) : (pack x).length = 2*x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change (true::b::pack x).length = _
    rw [List.length_cons,List.length_cons,List.length_cons,ih]
    omega

namespace Encode

abbrev State := Fin 14
abbrev Config := TM0.Cfg (Option Bool) State

-- Save the input bit b while inserting a true symbol at the right of the prefix.
-- c is the symbol carried one position to the left. The erased input cell is a delimiter.
def home (b : Bool) : State := if b then 4 else 3
def shift (b c : Bool) : State :=
  if b then (if c then 9 else 8) else (if c then 7 else 6)
def replace (b c : Bool) : State :=
  if b then (if c then 13 else 12) else (if c then 11 else 10)

def fill (b c : Bool) (a : Option Bool) : Option (State × TM0.Stmt (Option Bool)) :=
  some (match a with | none => home b | some d => shift b d, .write (some c))

def seek (b : Bool) (a : Option Bool) : Option (State × TM0.Stmt (Option Bool)) :=
  match a with
  | none => some (5,.write (some b))
  | some _ => some (home b,.move .right)

def M : Machine 13 := fun q a =>
  match q.val with
  | 0 => match a with
    | none => some (1,.move .left)
    | some b => some (shift b true,.write none)
  | 1 => if a.isSome then some (1,.move .left) else some (2,.move .right)
  | 2 => none
  | 3 => seek false a
  | 4 => seek true a
  | 5 => some (0,.move .right)
  | 6 => some (10,.move .left)
  | 7 => some (11,.move .left)
  | 8 => some (12,.move .left)
  | 9 => some (13,.move .left)
  | 10 => fill false false a
  | 11 => fill false true a
  | 12 => fill true false a
  | _ => fill true true a

abbrev tick (v : Option Config) := v.bind (TM0.step M)
def run (x y : Config) (k : ℕ) : Prop := tick^[k] (some x) = some y

theorem chain {x y z : Config} {i j : ℕ} (h : run x y i) (g : run y z j) :
    run x z (i+j) := by
  unfold run at *
  rw [Nat.add_comm,Function.iterate_add_apply,h,g]

def pos (q : State) (l : Word) (r : List (Option Bool)) : Config :=
  ⟨q,Tape.mk₂ (l.map some) r⟩

-- Walk left until the first blank, write the last carried bit, then return.
-- The arbitrary suffix may contain a blank and is never read by this subroutine.
theorem insert (b c : Bool) (l : Word) (a : Option Bool) (r : List (Option Bool)) :
    run (pos (shift b c) l (a::r)) (pos (home b) (c::l) (a::r)) (3*l.length+3) := by
  induction l generalizing c a r with
  | nil =>
    have h0 : run (pos (shift b c) [] (a::r)) (pos (replace b c) [] (none::a::r)) 1 := by
      cases b <;> cases c <;> rfl
    have h1 : run (pos (replace b c) [] (none::a::r)) (pos (home b) [] (some c::a::r)) 1 := by
      cases b <;> cases c <;> rfl
    have ret : run (pos (home b) [] (some c::a::r)) (pos (home b) [c] (a::r)) 1 := by
      cases b <;> rfl
    change run _ _ 3
    exact chain (chain h0 h1) ret
  | cons d l ih =>
    have h : run (pos (shift b c) (d::l) (a::r))
        (pos (shift b d) l (some c::a::r)) 2 := by
      cases b <;> cases c <;> cases d <;> rfl
    have ret : run (pos (home b) (d::l) (some c::a::r))
        (pos (home b) (c::d::l) (a::r)) 1 := by cases b <;> rfl
    rw [List.length_cons, show 3*(l.length+1)+3 = 2+(3*l.length+3)+1 by omega]
    exact chain (chain h (ih d (some c) (a::r))) ret

def stage (l x : Word) := pos 0 l (x.map some)

theorem grow (l x : Word) (b : Bool) :
    run (stage l (b::x)) (stage (b::true::l) x) (3*l.length+6) := by
  have h0 : run (stage l (b::x)) (pos (shift b true) l (none::x.map some)) 1 := rfl
  have h1 := insert b true l none (x.map some)
  have h2 : run (pos (home b) (true::l) (none::x.map some))
      (stage (b::true::l) x) 2 := by cases b <;> rfl
  rw [show 3*l.length+6 = 1+(3*l.length+3)+2 by omega]
  exact chain (chain h0 h1) h2

theorem process (l x : Word) :
    run (stage l x) (stage ((pack x).reverse ++ l) [])
      (3*l.length*x.length+3*x.length^2+3*x.length) := by
  induction x generalizing l with
  | nil => simp only [List.length_nil, Nat.mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Nat.add_zero]; rfl
  | cons b x ih =>
    have eq : (pack (b::x)).reverse ++ l = (pack x).reverse ++ (b::true::l) := by
      change (true::b::pack x).reverse ++ l = _
      simp [List.append_assoc]
    rw [eq,List.length_cons,show
        3*l.length*(x.length+1)+3*(x.length+1)^2+3*(x.length+1) =
        3*l.length+6+(3*(b::true::l).length*x.length+3*x.length^2+3*x.length) by
          simp only [List.length_cons]; ring]
    exact chain (grow l x b) (ih (b::true::l))

def back (l r : Word) : Config := ⟨1,UnaryGenerator.left l r⟩

theorem rewind (l r : Word) :
    run (back l r) (pos 2 [] ((l.reverse ++ r).map some)) (l.length+1) := by
  induction l generalizing r with
  | nil =>
    change some (⟨2,(UnaryGenerator.left [] r).move .right⟩ : Config) = some (pos 2 [] (r.map some))
    rw [UnaryGenerator.turn_right]
    rfl
  | cons b l ih =>
    have h : run (back (b::l) r) (back l (b::r)) 1 := rfl
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.one_add] using chain h (ih (b::r))

theorem exact_run (x : Word) :
    run (TM0.init (x.map some)) (pos 2 [] ((pack x).map some))
      (3*x.length^2+5*x.length+2) := by
  have h0 := process [] x
  simp only [List.append_nil,List.length_nil,Nat.mul_zero,Nat.zero_mul,Nat.zero_add] at h0
  have h1 : run (stage (pack x).reverse []) (back (pack x).reverse []) 1 := by
    change some (⟨1,(UnaryGenerator.right (pack x).reverse []).move .left⟩ : Config) = some _
    rw [UnaryGenerator.turn_left]
    rfl
  have h2 := rewind (pack x).reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,pack_length] at h2
  rw [show 3*x.length^2+5*x.length+2 = 3*x.length^2+3*x.length+1+(2*x.length+1) by ring]
  exact chain (chain h0 h1) h2

theorem clean (x : Word) : CleanBind.Clean M x (pack x) (3*(x.length+1)^2) := by
  refine ⟨_,_,?_,exact_run x,rfl,rfl⟩
  rw [show 3*(x.length+1)^2 = 3*x.length^2+5*x.length+2+(x.length+1) by ring]
  exact Nat.le_add_right _ _

end Encode

theorem encode : CleanBind.PolyClean id (fun x : Word => x.flatMap (fun b => [true,b])) :=
  ⟨13,Encode.M,3,2,Encode.clean⟩

namespace Decode

abbrev State := Fin 12
abbrev Config := TM0.Cfg (Option Bool) State
abbrev Cells := List (Option Bool)

-- Erase the tag of the next pair. Move to the left margin and push the
-- decoded prefix right by one cell, stopping at the erased tag.
def push (c : Option Bool) : State :=
  match c with
  | none => 3
  | some false => 4
  | some true => 5

def carry (b : Bool) : State := if b then 7 else 6

def shift (c a : Option Bool) : Option (State × TM0.Stmt (Option Bool)) :=
  some (match a with | none => 8 | some b => carry b, .write c)

def M : Machine 11 := fun q a =>
  match q.val with
  | 0 => if a.isSome then some (1,.write none) else some (9,.move .left)
  | 1 => some (2,.move .left)
  | 2 => if a.isSome then some (2,.move .left) else some (3,.move .right)
  | 3 => shift none a
  | 4 => shift (some false) a
  | 5 => shift (some true) a
  | 6 => some (4,.move .right)
  | 7 => some (5,.move .right)
  | 8 => some (11,.move .right)
  | 9 => if a.isSome then some (9,.move .left) else some (10,.move .right)
  | 10 => none
  | _ => some (0,.move .right)

abbrev tick (v : Option Config) := v.bind (TM0.step M)
def run (x y : Config) (k : ℕ) : Prop := tick^[k] (some x) = some y

theorem chain {x y z : Config} {i j : ℕ} (h : run x y i) (g : run y z j) :
    run x z (i+j) := by
  unfold run at *
  rw [Nat.add_comm,Function.iterate_add_apply,h,g]

def pos (q : State) (l r : Cells) : Config := ⟨q,Tape.mk₂ l r⟩

def back (q : State) (l : Word) (r : Cells) : Config :=
  ⟨q,⟨(ListBlank.mk (l.map some)).head,(ListBlank.mk (l.map some)).tail,ListBlank.mk r⟩⟩

theorem enter_left (q v : State) (l : Word) (r : Cells)
    (h : M q (ListBlank.mk r).head = some (v,.move .left)) :
    run (pos q (l.map some) r) (back v l r) 1 := by
  change (M q (ListBlank.mk r).head).map _ = _
  rw [h]
  change some (⟨v,(Tape.mk₂ (l.map some) r).move .left⟩ : Config) = _
  simp only [Tape.mk₂,Tape.move,Tape.mk',ListBlank.cons_head_tail,back]

theorem scan_left (v w : State) (l : Word) (r : Cells)
    (hs : ∀ b, M v (some b) = some (v,.move .left))
    (he : M v none = some (w,.move .right)) :
    run (back v l r) (pos w [] (l.reverse.map some ++ r)) (l.length+1) := by
  induction l generalizing r with
  | nil =>
    change run (back v [] r) (pos w [] r) 1
    change (M v none).map _ = _
    rw [he]
    change some (⟨w,(back v [] r).Tape.move .right⟩ : Config) = _
    simp only [back,pos,Tape.move,Tape.mk₂,Tape.mk',List.map_nil,ListBlank.cons_head_tail]
  | cons b l ih =>
    have h : run (back v (b::l) r) (back v l (some b::r)) 1 := by
      change (M v (some b)).map _ = _
      rw [hs]
      rfl
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append,List.length_cons,Nat.one_add] using chain h (ih (some b::r))

theorem compress (x : Word) (c : Option Bool) (l r : Cells) :
    run (pos (push c) l (x.map some ++ none::r))
      (pos 11 (x.reverse.map some ++ c::l) r) (2*x.length+2) := by
  induction x generalizing c l with
  | nil =>
    cases c with
    | none => rfl
    | some b => cases b <;> rfl
  | cons b x ih =>
    have step : run (pos (push c) l ((b::x).map some ++ none::r))
        (pos (push (some b)) (c::l) (x.map some ++ none::r)) 2 := by
      cases c with
      | none => cases b <;> rfl
      | some d => cases d <;> cases b <;> rfl
    rw [List.length_cons,show 2*(x.length+1)+2 = 2+(2*x.length+2) by omega]
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append] using chain step (ih (some b) (c::l))

theorem trim_blank (l : Cells) : ListBlank.mk (l ++ [none]) = ListBlank.mk l := by
  have h : ListBlank.mk ([none] : Cells) = ListBlank.mk [] :=
    ListBlank.cons_head_tail (ListBlank.mk [])
  rw [← ListBlank.append_mk,h,ListBlank.append_mk,List.append_nil]

def stage (l x : Word) := pos 0 (l.map some) ((pack x).map some)

theorem shrink (l x : Word) (b : Bool) :
    run (stage l (b::x)) (stage (b::l) x) (3*l.length+6) := by
  let r := some b :: (pack x).map some
  have erase : run (stage l (b::x)) (pos 1 (l.map some) (none::r)) 1 := rfl
  have start := enter_left 1 2 l (none::r) rfl
  have scan := scan_left 2 3 l (none::r) (fun _ => rfl) rfl
  have slide := compress l.reverse none [] r
  rw [List.reverse_reverse,List.length_reverse] at slide
  have he : pos 11 (l.map some ++ [none]) r = pos 11 (l.map some) r := by
    unfold pos Tape.mk₂
    rw [trim_blank]
  rw [he] at slide
  have last : run (pos 11 (l.map some) r) (stage (b::l) x) 1 := rfl
  rw [show 3*l.length+6 = 1+1+(l.length+1)+(2*l.length+2)+1 by omega]
  exact chain (chain (chain (chain erase start) scan) slide) last

theorem process (l x : Word) :
    ∃ k, 2*k = 6*l.length*x.length+3*x.length^2+9*x.length ∧
      run (stage l x) (stage (x.reverse ++ l) []) k := by
  induction x generalizing l with
  | nil => exact ⟨0,by simp,rfl⟩
  | cons b x ih =>
    obtain ⟨k,hk,h⟩ := ih (b::l)
    refine ⟨3*l.length+6+k,?_,?_⟩
    · rw [List.length_cons] at hk ⊢
      rw [Nat.mul_add 2 _ k,hk]
      ring
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
        chain (shrink l x b) h

theorem exact_run (x : Word) :
    ∃ k, 2*k = 3*x.length^2 + 11*x.length + 4 ∧
      run (TM0.init ((pack x).map some)) (pos 10 [] (x.map some)) k := by
  obtain ⟨k,hk,h⟩ := process [] x
  simp only [List.append_nil,List.length_nil,Nat.mul_zero,Nat.zero_mul,Nat.zero_add] at hk h
  have h0 := enter_left 0 9 x.reverse [] rfl
  have h1 := scan_left 9 10 x.reverse [] (fun _ => rfl) rfl
  rw [List.reverse_reverse,List.length_reverse,List.append_nil] at h1
  refine ⟨k+1+(x.length+1),?_,chain (chain h h0) h1⟩
  omega

theorem clean (x : Word) : CleanBind.Clean M (pack x) x (2*((pack x).length+1)^2) := by
  obtain ⟨k, hk, hr⟩ := exact_run x
  refine ⟨k,_,?_,hr,rfl,rfl⟩
  rw [pack_length,show 2*(2*x.length+1)^2 = 8*x.length^2+8*x.length+2 by ring]
  omega

end Decode

theorem decode : CleanBind.PolyClean (fun x : Word => x.flatMap (fun b => [true,b])) id :=
  ⟨11,Decode.M,2,2,Decode.clean⟩

theorem encode_family {ι : Type} (x : ι → Word) :
    CleanBind.PolyClean x (fun i => pack (x i)) :=
  ⟨13,Encode.M,3,2,fun i => Encode.clean (x i)⟩

theorem decode_family {ι : Type} (x : ι → Word) :
    CleanBind.PolyClean (fun i => pack (x i)) x :=
  ⟨11,Decode.M,2,2,fun i => Decode.clean (x i)⟩

theorem transfer {ι : Type} {x y : ι → Word}
    (h : CleanBind.PolyClean (fun i => pack (x i)) (fun i => pack (y i))) :
    CleanBind.PolyClean x y :=
  CleanBind.compose_clean (CleanBind.compose_clean (encode_family x) h) (decode_family y)

end PairCodec

namespace PairSim
open Turing PEqualBQP.UniformLanguages
abbrev A := Option Bool
abbrev B := ListBlank A
abbrev Q (s : ℕ) := Fin 17 × Fin (s+1)
abbrev PairCfg (s : ℕ) := TM0.Cfg A (Q s)
variable {s : ℕ}

def tag (a : A) := a.map (fun _ => true)
def encode (x : Word) : Word := x.flatMap (fun b => [true,b])
def renc (r : B) : B := r.flatMap (fun a => [tag a,a]) ⟨2,rfl⟩
def lenc (l : List A) : B := ListBlank.mk (l.flatMap (fun a => [a,some true]))

theorem rcons (r : B) (a : A) :
    renc (r.cons a) = ((renc r).cons a).cons (tag a) := by
  rw [renc, ListBlank.cons_flatMap]
  rfl

theorem rsplit (r : B) :
    renc r = ((renc r.tail).cons r.head).cons (tag r.head) := by
  rw [← rcons, ListBlank.cons_head_tail]

theorem rword (x : Word) : renc (ListBlank.mk (x.map some)) =
    ListBlank.mk ((encode x).map some) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change renc ((ListBlank.mk (x.map some)).cons (some b)) = _
    rw [rcons,ih]
    rfl

def machine (M : Machine s) : TM0.Machine A (Q s) := fun ⟨p,q⟩ a =>
  match p.val with
  | 0 => some ((1,q),.move .right)
  | 1 =>
    match M q a with
    | none => some ((8,q),.move .left)
    | some (j,.write b) => some ((1,j),.write b)
    | some (j,.move .left) => some ((if a.isSome then 2 else 3,j),.move .left)
    | some (j,.move .right) => some ((4,j),.move .left)
  | 2 => some ((6,q),.write (some true))
  | 3 => some ((6,q),.write none)
  | 4 => some ((5,q),.write (some true))
  | 5 => some ((7,q),.move .right)
  | 6 => some ((1,q),.move .left)
  | 7 => some ((0,q),.move .right)
  | 8 => some ((9,q),.write (some true))
  | 9 => some ((10,q),.move .left)
  | 10 => some ((11,q),.write none)
  | 11 => some ((12,q),.move .left)
  | 12 => if a.isSome then some ((9,q),.write none) else some ((13,q),.move .right)
  | 13 => if a.isSome then some ((14,q),.move .right) else some ((13,q),.move .right)
  | 14 => some ((if a.isSome then 15 else 16,q),.move .left)
  | 16 => some ((15,q),.write none)
  | _ => none

def cfg (q : Fin (s+1)) (a : A) (l : List A) (u : A) (r : B) : PairCfg s :=
  ⟨(1,q),a,(lenc l).cons u,renc r⟩

def run (M : Machine s) (x y : PairCfg s) (k : ℕ) : Prop :=
  (fun o => Option.bind o (TM0.step (machine M)))^[k] (some x) = some y

variable (M : Machine s) (q j : Fin (s+1)) (a : A) (l : List A) (u : A) (r : B)

theorem chain {x y z : PairCfg s} {k t : ℕ} (h : run M x y k) (g : run M y z t) :
    run M x z (k+t) := by
  unfold run at *
  rw [Nat.add_comm k t, Function.iterate_add_apply, h, g]

theorem write (b : A) (h : M q a = some (j,.write b)) :
    run M (cfg q a l u r) (cfg j b l u r) 1 := by
  change (machine M (1,q) a).map _ = _
  simp only [machine,h]
  rfl

theorem right (h : M q a = some (j,.move .right)) :
    run M (cfg q a l u r) (cfg j r.head (a::l) (tag r.head) r.tail) 5 := by
  unfold run cfg
  rw [rsplit r]
  revert r
  intro r
  refine r.induction_on ?_
  intro r
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply, Option.bind_some,
    TM0.step,machine,h,Tape.move,Tape.write]
  rfl

theorem left (h : M q a = some (j,.move .left)) :
    ∃ b v, ListBlank.mk l = (ListBlank.mk l.tail).cons b ∧
    run M (cfg q a l u r) (cfg j b l.tail v (r.cons a)) 3 := by
  cases l with
  | nil =>
    refine ⟨none,none,?_,?_⟩
    · exact (ListBlank.cons_head_tail (ListBlank.mk ([]:List A))).symm
    have e : (lenc []).cons none = lenc [] := ListBlank.cons_head_tail (ListBlank.mk ([]:List A))
    unfold run cfg
    rw [rcons,List.tail_nil,e]
    cases a <;> simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,
      Option.bind_some,TM0.step,machine,h,Tape.move,Tape.write] <;> rfl
  | cons b l =>
    refine ⟨b,some true,rfl,?_⟩
    unfold run cfg
    rw [rcons]
    cases a <;> simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,
      Option.bind_some,TM0.step,machine,h,Tape.move,Tape.write] <;> rfl

theorem simulate (x : Word) (k : ℕ) (z : CleanBind.Cfg s)
    (e : (CleanBind.tick M)^[k] (some (TM0.init (x.map some))) = some z) :
    ∃ (d : ℕ) (w : List A) (v : A), d ≤ 5*k+1 ∧ w.length ≤ k ∧
    ListBlank.mk w = z.Tape.left ∧
    run M (TM0.init ((encode x).map some)) (cfg z.q z.Tape.head w v z.Tape.right) d := by
  induction k generalizing z with
  | zero =>
    simp only [Function.iterate_zero_apply,Option.some.injEq] at e
    subst z
    refine ⟨1,[],tag (ListBlank.mk (x.map some)).head,by decide,by decide,rfl,?_⟩
    unfold TM0.init Tape.mk₁ Tape.mk₂
    rw [← rword, rsplit]
    cases x <;> rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at e
    cases ht : (CleanBind.tick M)^[k] (some (TM0.init (x.map some))) with
    | none => rw [ht] at e; change (none : Option (CleanBind.Cfg s)) = some z at e; cases e
    | some y =>
      obtain ⟨d,w,v,hd,hw,hl,hr⟩ := ih y ht
      rw [ht] at e
      change TM0.step M y = some z at e
      simp only [TM0.step,Option.map_eq_some_iff] at e
      rcases e with ⟨⟨j,u⟩,h,rfl⟩
      cases u with
      | write b => exact ⟨d+1,w,v,by omega, by omega,hl,chain M hr (write M _ _ _ _ _ _ b h)⟩
      | move dir =>
        cases dir with
        | right =>
          refine ⟨d+5,y.Tape.head::w,tag y.Tape.right.head,by omega,by simp; omega,?_,
            chain M hr (right M _ _ _ _ _ _ h)⟩
          change (ListBlank.mk w).cons _ = y.Tape.left.cons _
          rw [hl]
        | left =>
          obtain ⟨b,t,he,hs⟩ := left M y.q j y.Tape.head w v y.Tape.right h
          have hb : y.Tape.left.head = b := by rw [← hl,he,ListBlank.head_cons]
          refine ⟨d+3,w.tail,t,by omega,by simp; omega,?_,?_⟩
          · change ListBlank.mk w.tail = y.Tape.left.tail
            rw [← hl,he,ListBlank.tail_cons]
          · change run M _ (cfg j y.Tape.left.head w.tail t (y.Tape.right.cons y.Tape.head)) _
            rw [hb]
            exact chain M hr hs

def pad : ℕ → B → B
  | 0,b => b
  | n+1,b => (pad n b).cons none

theorem pad_step (n : ℕ) (b : B) : pad n (b.cons none) = pad (n+1) b := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (ListBlank.cons none) ih

def atHead (p : Fin 17) (q : Fin (s+1)) (l : B) (r : B) : PairCfg s := ⟨(p,q),Tape.mk' l r⟩
def emp : B := ListBlank.mk []
theorem clear (b : B) :
    run M (atHead 9 q (lenc l) b) (atHead 13 q emp (pad (2*l.length+1) b)) (4*l.length+4) := by
  induction l generalizing b with
  | nil =>
    have h : emp.cons none = emp := ListBlank.cons_head_tail emp
    obtain ⟨v,d,rfl⟩ := ListBlank.exists_cons b
    refine d.induction_on ?_
    intro w
    change run M _ (atHead 13 q emp ((ListBlank.mk (v::w)).cons none)) 4
    rw [show atHead 13 q emp ((ListBlank.mk (v::w)).cons none) =
        atHead 13 q (emp.cons none) ((ListBlank.mk (v::w)).cons none) by rw [h]]
    unfold run
    rfl
  | cons a l ih =>
    have h : run M (atHead 9 q (lenc (a::l)) b)
        (atHead 9 q (lenc l) ((b.cons none).cons none)) 4 := by
      obtain ⟨v,d,rfl⟩ := ListBlank.exists_cons b
      refine d.induction_on ?_
      intro w
      unfold run
      rfl
    have H := chain M h (ih ((b.cons none).cons none))
    rw [pad_step,pad_step] at H
    rw [List.length_cons, show 2*(l.length+1)+1 = 2*l.length+1+1+1 by omega,
      show 4*(l.length+1)+4 = 4+(4*l.length+4) by omega]
    exact H

theorem sweep (b : B) (n : ℕ) :
    run M (atHead 13 q emp (pad n b)) (atHead 13 q emp b) n := by
  induction n with
  | zero => unfold run; rfl
  | succ n ih =>
    have one : run M (atHead 13 q emp (pad (n+1) b)) (atHead 13 q emp (pad n b)) 1 := by
      rw [pad]
      generalize pad n b = c
      have e : emp.cons none = emp := ListBlank.cons_head_tail emp
      refine c.induction_on ?_
      intro w
      rw [show atHead 13 q emp (ListBlank.mk w) =
        atHead 13 q (emp.cons none) (ListBlank.mk w) by rw [e]]
      unfold run
      rfl
    rw [show n+1 = 1+n by omega] at *
    exact chain M one ih

theorem finish (h : M q a = none) :
    ∃ k, k ≤ 6*l.length+11 ∧
      run M (cfg q a l u r) (atHead 15 q emp (renc (r.cons a))) k := by
  let b := ((renc r).cons a).cons (some true)
  have ini : run M (cfg q a l u r) (atHead 9 q (lenc l) b) 2 := by
    unfold run cfg b
    generalize renc r = c
    refine c.induction_on ?_
    intro w
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,Option.bind_some,
      TM0.step,machine,h,Tape.move,Tape.write]
    rfl
  have t := chain M (chain M ini (clear M q l b)) (sweep M q b (2*l.length+1))
  have last : ∃ k, k ≤ 3 ∧ run M (atHead 13 q emp b) (atHead 15 q emp (renc (r.cons a))) k := by
    unfold b run
    rw [rcons]
    generalize renc r = w
    refine w.induction_on ?_
    intro w
    cases a with
    | none => exact ⟨3,by decide,rfl⟩
    | some a => exact ⟨2,by decide,rfl⟩
  obtain ⟨d,hd,hf⟩ := last
  exact ⟨_,by omega,chain M t hf⟩

def labels (s : ℕ) : Q s ≃ Fin (17*s+16+1) :=
  finProdFinEquiv.trans (finCongr (by omega))

theorem labels_zero : labels s default = 0 := by
  apply Fin.ext
  change (0 + (s+1)*0 : ℕ) = 0
  simp

def linear : Machine (17*s+16) := fun i b =>
  (machine M ((labels s).symm i) b).map fun ju => (labels s ju.1, ju.2)

def relabel (x : PairCfg s) : CleanBind.Cfg (17*s+16) := ⟨labels s x.q,x.Tape⟩

theorem one_tick (z : PairCfg s) :
    CleanBind.tick (linear M) (some (relabel z)) = (TM0.step (machine M) z).map relabel := by
  rcases z with ⟨p,T⟩
  simp only [CleanBind.tick,Option.bind_some,relabel,TM0.step,linear,Equiv.symm_apply_apply]
  cases h : machine M p T.head with
  | none => rfl
  | some ju => rcases ju with ⟨j,u⟩; cases u <;> rfl

theorem run_linear (x y : PairCfg s) (k : ℕ) (h : run M x y k) :
    (CleanBind.tick (linear M))^[k] (some (relabel x)) = some (relabel y) := by
  let f := fun o => Option.bind o (TM0.step (machine M))
  have H : ∀ i, (CleanBind.tick (linear M))^[i] (some (relabel x)) =
      (f^[i] (some x)).map relabel := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' f,ih]
      cases e : f^[i] (some x) with
      | none => rfl
      | some z => exact one_tick M z
  rw [H]
  change f^[k] (some x) = some y at h
  rw [h]
  rfl

theorem cleans (x y : Word) (t : ℕ) (h : OutputsWithin M x y t) :
    CleanBind.Clean (linear M) (encode x) (encode y) (11*t+12) := by
  obtain ⟨z,⟨⟨⟨k,he⟩,hk⟩⟩,hh,hy⟩ := h
  change k ≤ t at hk
  obtain ⟨d,w,v,hd,hw,_,hr⟩ := simulate M x k z he
  have halt : M z.q z.Tape.head = none := by
    simpa only [TM0.step,Option.map_eq_none_iff] using hh
  obtain ⟨j,hj,hf⟩ := finish M _ _ w v z.Tape.right halt
  change z.Tape.right.cons z.Tape.head = ListBlank.mk (y.map some) at hy
  rw [hy,rword] at hf
  have rr := run_linear M _ _ _ (chain M hr hf)
  have init : relabel (TM0.init ((encode x).map some) : PairCfg s) =
      TM0.init ((encode x).map some) := by
    unfold relabel TM0.init
    rw [labels_zero]
    rfl
  rw [init] at rr
  refine ⟨d+j,_,by omega,rr,?_,rfl⟩
  change CleanBind.tick (linear M) (some (relabel _)) = none
  rw [one_tick]
  rfl

theorem encoded_clean {ι : Type} {x y : ι → Word} (h : PolyTransduces x y) :
    CleanBind.PolyClean (fun i => encode (x i)) (fun i => encode (y i)) := by
  obtain ⟨s,N,a,p,ht⟩ := h
  refine ⟨_,linear N,11*a+12,p,fun i => ?_⟩
  obtain ⟨k,z,hk,he,hh,hy⟩ := cleans N _ _ _ (ht i)
  refine ⟨k,z,?_,he,hh,hy⟩
  have hp : (x i).length + 1 ≤ (encode (x i)).length + 1 := by
    change (x i).length + 1 ≤ (PairCodec.pack (x i)).length + 1
    rw [PairCodec.pack_length]
    omega
  have ha := Nat.pow_le_pow_left hp p
  have hb : 1 ≤ ((encode (x i)).length+1)^p := Nat.one_le_pow _ _ (Nat.succ_pos _)
  rw [Nat.add_mul,Nat.mul_assoc]
  exact le_trans hk (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))
    (by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left 12 hb)))

theorem clean {ι : Type} {x y : ι → Word} (h : PolyTransduces x y) :
    CleanBind.PolyClean x y :=
  CleanBind.compose_clean (CleanBind.compose_clean (PairCodec.encode_family x) (encoded_clean h))
    (PairCodec.decode_family y)

end PairSim

namespace Indexed
open PEqualBQP.UniformLanguages CleanBind
/-- The degree for the two consecutive runs only needs to dominate the
    first clock and the degree of the second clock evaluated on the first output. -/
theorem bound {s : ℕ} {M : Machine s} {x y : Word} (a p b q : ℕ)
    (h : Clean M x y (a*(x.length+1)^p)) :
    b*(y.length+1)^q + (a*(x.length+1)^p + 1) ≤
      (b*(1+a)^q + (a+1)) * (x.length+1)^max p (max p 1*q) := by
  let n := x.length+1
  have hn : 1 ≤ n := Nat.succ_pos _
  have h₁ : n ≤ n^(max p 1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hn (le_max_right p 1)
  have h₂ := Nat.mul_le_mul_left a (Nat.pow_le_pow_right hn (le_max_left p 1))
  have hy : y.length+1 ≤ (1+a)*n^(max p 1) := by
    rw [Nat.add_mul,one_mul]
    have ho : y.length ≤ x.length+a*n^p := CleanBounds.output_bound M _ _ _ (forget h)
    change x.length+1 ≤ n^(max p 1) at h₁
    omega
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · apply le_trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_left hy q))
    rw [mul_pow,←pow_mul,←mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _))
  · rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
      (Nat.one_le_pow _ _ hn)

theorem trans {ι : Type} {x y z : ι → Word} (f : PolyTransduces x y)
    (g : PolyTransduces y z) : PolyTransduces x z := by
  obtain ⟨s,M,a,p,first⟩ := PairSim.clean f
  obtain ⟨r,N,b,q,last⟩ := g
  refine ⟨_, join M N, b*(1+a)^q+(a+1), max p (max p 1*q), fun i => ?_⟩
  exact CleanBind.bind M N _ _ _ _ _ _ (first i) (last i) (bound a p b q (first i))
end Indexed
namespace Gap
open PEqualBQP.UniformLanguages
theorem follow (f : Word → Bool) (g : Bool × Word → Word)
    (h : PolyTransduces id (fun x => f x :: x))
    (hg : PolyTransduces (fun p : Bool × Word => p.1 :: p.2) g) :
    PolyTransduces id (fun x => g (f x,x)) := by
  obtain ⟨s,M,c,k,run⟩ := hg
  exact Indexed.trans h ⟨s,M,c,k,fun x => run (f x,x)⟩
end Gap




end PEqualBQP.Outside.L_child_f65b969a9d983986f16086dd21f772165dd8c684ffb04a8fe2ade18061f8d7a8

open PEqualBQP.Outside.L_child_f65b969a9d983986f16086dd21f772165dd8c684ffb04a8fe2ade18061f8d7a8

theorem PEqualBQP.Outside.L_child_f65b969a9d983986f16086dd21f772165dd8c684ffb04a8fe2ade18061f8d7a8 :
    ∀ (x1 : PEqualBQP.UniformLanguages.Word → Bool) (x2 : Bool × PEqualBQP.UniformLanguages.Word → PEqualBQP.UniformLanguages.Word), (PEqualBQP.UniformLanguages.PolyTransduces id fun (x3 : PEqualBQP.UniformLanguages.Word) => x1 x3 :: x3) → PEqualBQP.UniformLanguages.PolyTransduces (fun (x4 : Bool × PEqualBQP.UniformLanguages.Word) => x4.1 :: x4.2) x2 → PEqualBQP.UniformLanguages.PolyTransduces id fun (x5 : PEqualBQP.UniformLanguages.Word) => x2 (x1 x5, x5) := by
  intro f g h hg
  exact Gap.follow f g h hg
