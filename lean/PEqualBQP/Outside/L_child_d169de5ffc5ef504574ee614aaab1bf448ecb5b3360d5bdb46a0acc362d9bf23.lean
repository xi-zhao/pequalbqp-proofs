import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_child_d169de5ffc5ef504574ee614aaab1bf448ecb5b3360d5bdb46a0acc362d9bf23
namespace CounterLang

open PEqualBQP.UniformLanguages

abbrev Env := List ℕ

def read (i : ℕ) (v : Env) : ℕ := v[i]?.getD 0

inductive Num : (Env → ℕ) → Prop
  | const (a : ℕ) : Num (fun _ => a)
  | var (i : ℕ) : Num (read i)
  | add {f g} : Num f → Num g → Num (fun v => f v + g v)
  | sub {f g} : Num f → Num g → Num (fun v => f v - g v)
  | mul {f g} : Num f → Num g → Num (fun v => f v * g v)
  | cond {a b f g} : Num a → Num b → Num f → Num g →
      Num (fun v => if a v < b v then f v else g v)

inductive Print : (Env → Word) → Prop
  | fieldOf {f} : Num f → Print (fun v => field (f v))
  | nil : Print (fun _ => [])
  | append {f g} : Print f → Print g → Print (fun v => f v ++ g v)
end CounterLang

namespace CounterLang
open PEqualBQP.UniformLanguages

theorem Num.pow {f} (hf : Num f) (k : ℕ) : Num (fun v => f v ^ k) := by
  induction k with
  | zero => simpa using (Num.const 1)
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

theorem Num.iteEq {a b f g} (ha : Num a) (hb : Num b) (hf : Num f) (hg : Num g) :
    Num (fun v => if a v = b v then f v else g v) := by
  convert Num.cond ha hb hg (Num.cond hb ha hg hf) using 1
  funext v
  split_ifs <;> first | rfl | omega

theorem read_tail (i : ℕ) (v : Env) : read i v.tail = read (i+1) v := by
  cases v <;> rfl

theorem Num.comp {f} (hf : Num f) (p : Env → Env)
    (hp : ∀ i, Num (fun v => read i (p v))) : Num (fun v => f (p v)) := by
  induction hf with
  | const a => exact Num.const a
  | var i => exact hp i
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j
  | sub _ _ i j => exact i.sub j
  | cond _ _ _ _ i j k l => exact Num.cond i j k l

theorem Num.lift {f} (hf : Num f) : Num (fun v => f v.tail) := by
  apply hf.comp List.tail
  intro i
  simp only [read_tail]
  exact Num.var _
end CounterLang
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

-- A finite script expands to a TM0 with one state per instruction and one halt state.
inductive Cmd where
  | scan (d : Dir)
  | move (d : Dir)
  | put (b : Bool)

abbrev Code := List Cmd
abbrev Config (s : ℕ) := TM0.Cfg (Option Bool) (Fin (s+1))
abbrev Store := Tape (Option Bool)

def pc (p r : Code) : Fin (p.length+1) := ⟨p.length - r.length, by omega⟩
def next {s : ℕ} (q : Fin (s+1)) : Fin (s+1) := ⟨min (q.val + 1) s, by omega⟩

def machine (p : Code) : Machine p.length := fun q a =>
  match p[q.val]? with
  | none => none
  | some (.move d) => some (next q, .move d)
  | some (.put b) => some (next q, .write (some b))
  | some (.scan d) =>
    match a with
    | some _ => some (q, .move d)
    | none => some (next q, .write none)

def cfg (p r : Code) (t : Store) : Config p.length := ⟨pc p r, t⟩

abbrev tick (p : Code) (v : Option (Config p.length)) := v.bind (TM0.step (machine p))

def runs (p : Code) (r : Code) (t : Store) (r' : Code) (t' : Store) (k : ℕ) : Prop :=
  (tick p)^[k] (some (cfg p r t)) = some (cfg p r' t')

theorem chain {p r r' r'' : Code} {t t' t'' : Store} {k j : ℕ}
    (h : runs p r t r' t' k) (h' : runs p r' t' r'' t'' j) :
    runs p r t r'' t'' (j+k) := by
  unfold runs at *
  rw [Function.iterate_add_apply, h, h']

theorem fetch {p r : Code} {c : Cmd} (h : (c :: r) <:+ p) :
    p[(pc p (c :: r)).val]? = some c := by
  obtain ⟨a,rfl⟩ := h
  have hv : (pc (a ++ c :: r) (c :: r)).val = a.length := by
    simp [pc]
  rw [hv, List.getElem?_append_right (le_refl _)]
  simp

theorem advance {p r : Code} {c : Cmd} (h : (c :: r) <:+ p) :
    next (pc p (c :: r)) = pc p r := by
  have ht := h.length_le
  rw [List.length_cons] at ht
  apply Fin.ext
  simp only [pc, next, List.length_cons]
  omega

theorem move {p r : Code} {d : Dir} (h : (Cmd.move d :: r) <:+ p) (t : Store) :
    runs p (.move d :: r) t r (t.move d) 1 := by
  change (machine p (pc p (.move d :: r)) t.head).map _ = _
  simp only [machine, fetch h, advance h]
  rfl

theorem put {p r : Code} {b : Bool} (h : (Cmd.put b :: r) <:+ p) (t : Store) :
    runs p (.put b :: r) t r (t.write (some b)) 1 := by
  change (machine p (pc p (.put b :: r)) t.head).map _ = _
  simp only [machine, fetch h, advance h]
  rfl

theorem scan_more {p r : Code} {d : Dir} (h : (Cmd.scan d :: r) <:+ p)
    (t : Store) {b : Bool} (ht : t.head = some b) :
    runs p (.scan d :: r) t (.scan d :: r) (t.move d) 1 := by
  change (machine p (pc p (.scan d :: r)) t.head).map _ = _
  have hm : machine p (pc p (.scan d :: r)) t.head =
      some (pc p (.scan d :: r), .move d) := by simp only [machine, fetch h, ht]
  rw [hm]
  rfl

theorem scan_empty {p r : Code} {d : Dir} (h : (Cmd.scan d :: r) <:+ p)
    (t : Store) (ht : t.head = none) : runs p (.scan d :: r) t r t 1 := by
  change (machine p (pc p (.scan d :: r)) t.head).map _ = _
  have hm : machine p (pc p (.scan d :: r)) t.head =
      some (pc p r, .write t.head) := by simp only [machine, fetch h, ht, advance h]
  rw [hm]
  change some (⟨pc p r,t.write t.head⟩ : Config p.length) = _
  rw [Tape.write_self]
  rfl

theorem halt (p : Code) (t : Store) : TM0.step (machine p) (cfg p [] t) = none := by
  simp [TM0.step, machine, cfg, pc]

-- l is the word to the left in nearest-first order. At an empty boundary the head is blank.
def right (l r : Word) : Store := Tape.mk₂ (l.map some) (r.map some)
def left (l r : Word) : Store :=
  ⟨(ListBlank.mk (l.map some)).head, (ListBlank.mk (l.map some)).tail, ListBlank.mk (r.map some)⟩

theorem turn_left (l r : Word) : (right l r).move .left = left l r := by
  simp only [right, left, Tape.mk₂, Tape.move, Tape.mk', ListBlank.cons_head_tail]

theorem turn_right (l r : Word) : (left l r).move .right = right l r := by
  rw [← turn_left, Tape.move_left_right]

theorem scan_right {p r : Code} (h : (Cmd.scan .right :: r) <:+ p) (l x : Word) :
    runs p (.scan .right :: r) (right l x) r (right (x.reverse ++ l) []) (x.length+1) := by
  induction x generalizing l with
  | nil => exact scan_empty h _ rfl
  | cons b x ih =>
    have hs : runs p (.scan .right :: r) (right l (b::x)) (.scan .right :: r)
        (right (b::l) x) 1 := scan_more h _ (b := b) rfl
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      using chain hs (ih (b::l))

theorem scan_left {p r : Code} (h : (Cmd.scan .left :: r) <:+ p) (x rgt : Word) :
    runs p (.scan .left :: r) (left x rgt) r (left [] (x.reverse ++ rgt)) (x.length+1) := by
  induction x generalizing rgt with
  | nil => exact scan_empty h _ rfl
  | cons b x ih =>
    have hs : runs p (.scan .left :: r) (left (b::x) rgt) (.scan .left :: r)
        (left x (b::rgt)) 1 := scan_more h _ (b := b) rfl
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      using chain hs (ih (b::rgt))

def emit (d : Dir) : Word → Code
  | [] => []
  | b::xs => .put b :: .move d :: emit d xs

theorem emit_right {p r : Code} (x l : Word) (h : (emit .right x ++ r) <:+ p) :
    runs p (emit .right x ++ r) (right l []) r (right (x.reverse ++ l) []) (2*x.length) := by
  induction x generalizing l with
  | nil => rfl
  | cons b x ih =>
    have h1 : (Cmd.put b :: .move .right :: (emit .right x ++ r)) <:+ p := h
    have h2 := (List.suffix_cons _ _).trans h1
    have h3 := (List.suffix_cons _ _).trans h2
    have hs : runs p (emit .right (b::x) ++ r) (right l []) (emit .right x ++ r)
        (right (b::l) []) (1+1) := chain (put h1 _) (move h2 _)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.mul_add, Nat.mul_one] using chain hs (ih (b::l) h3)

theorem emit_left {p r : Code} (x rgt : Word) (h : (emit .left x ++ r) <:+ p) :
    runs p (emit .left x ++ r) (left [] rgt) r (left [] (x.reverse ++ rgt)) (2*x.length) := by
  induction x generalizing rgt with
  | nil => rfl
  | cons b x ih =>
    have h1 : (Cmd.put b :: .move .left :: (emit .left x ++ r)) <:+ p := h
    have h2 := (List.suffix_cons _ _).trans h1
    have h3 := (List.suffix_cons _ _).trans h2
    have hs : runs p (emit .left (b::x) ++ r) (left [] rgt) (emit .left x ++ r)
        (left [] (b::rgt)) (1+1) := chain (put h1 _) (move h2 _)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.mul_add, Nat.mul_one] using chain hs (ih (b::rgt) h3)

def wrap (a b : Word) : Code :=
  .scan .right :: (emit .right b ++
    (.move .left :: .scan .left :: (emit .left a.reverse ++ [.move .right])))

-- Scan to the first blank, append b, scan left to the preceding blank, prepend a.
-- The extra right move puts the head on the first output symbol even if a is empty.
theorem wrap_runs (a b x : Word) :
    runs (wrap a b) (wrap a b) (right [] x) [] (right [] (a ++ x ++ b))
      (2*x.length + 2*a.length + 3*b.length + 4) := by
  let p := wrap a b
  let last : Code := [.move .right]
  let lp := emit .left a.reverse ++ last
  let back : Code := .move .left :: .scan .left :: lp
  let rp := emit .right b ++ back
  have h1 : (Cmd.scan .right :: rp) <:+ p := ⟨[],rfl⟩
  have h2 : (emit .right b ++ back) <:+ p := (List.suffix_cons _ _).trans h1
  have h3 : (Cmd.move .left :: .scan .left :: lp) <:+ p :=
    (List.suffix_append _ _).trans h2
  have h4 : (Cmd.scan .left :: lp) <:+ p := (List.suffix_cons _ _).trans h3
  have h5 : (emit .left a.reverse ++ last) <:+ p := (List.suffix_cons _ _).trans h4
  have h6 : (Cmd.move .right :: []) <:+ p := (List.suffix_append _ _).trans h5
  have s1 := scan_right h1 [] x
  rw [List.append_nil] at s1
  have s2 := emit_right b x.reverse h2
  rw [← List.reverse_append] at s2
  have s3 := move h3 (right (x ++ b).reverse [])
  rw [turn_left] at s3
  have s4 := scan_left h4 (x ++ b).reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_append] at s4
  have s5 := emit_left a.reverse (x ++ b) h5
  rw [List.reverse_reverse, ← List.append_assoc, List.length_reverse] at s5
  have s6 := move h6 (left [] (a ++ x ++ b))
  rw [turn_right] at s6
  have h := chain (chain (chain (chain (chain s1 s2) s3) s4) s5) s6
  convert h using 1
  · rfl
  · omega

end UnaryGenerator
namespace ComposedGenerators

open PEqualBQP.UniformLanguages Turing

theorem clean_wrap {ι : Type} (x : ι → Word) (a b : Word) :
    CleanBind.PolyClean x (fun i => a ++ x i ++ b) := by
  let p := UnaryGenerator.wrap a b
  refine ⟨p.length, UnaryGenerator.machine p, 2*a.length+3*b.length+4, 1, fun i => ?_⟩
  have h0 : UnaryGenerator.cfg p p (UnaryGenerator.right [] (x i)) = TM0.init ((x i).map some) := by
    have hz : UnaryGenerator.pc p p = 0 := by apply Fin.ext; simp [UnaryGenerator.pc]
    unfold UnaryGenerator.cfg
    rw [hz]
    rfl
  have hr := UnaryGenerator.wrap_runs a b (x i)
  change UnaryGenerator.runs p p (UnaryGenerator.right [] (x i)) []
    (UnaryGenerator.right [] (a ++ x i ++ b)) _ at hr
  unfold UnaryGenerator.runs at hr
  rw [h0] at hr
  refine ⟨_,_,?_,hr,UnaryGenerator.halt p _,rfl⟩
  rw [pow_one, Nat.mul_add, Nat.mul_one]
  have hmul := Nat.mul_le_mul_right (x i).length (show 2 ≤ 2*a.length + 3*b.length + 4 by omega)
  omega
end ComposedGenerators
namespace Register

open PEqualBQP.UniformLanguages Turing CleanBind
open UnaryGenerator (right left turn_left turn_right)

variable {s : ℕ}

def R (q : Fin (s+1)) (l r : Word) : Cfg s := ⟨q, right l r⟩
def L (q : Fin (s+1)) (l r : Word) : Cfg s := ⟨q, left l r⟩

def run (M : Machine s) (x y : Cfg s) (k : ℕ) : Prop :=
  (tick M)^[k] (some x) = some y

theorem chain {M : Machine s} {x y z : Cfg s} {i j : ℕ}
    (f : run M x y i) (g : run M y z j) : run M x z (i+j) := by
  unfold run at *
  rw [Nat.add_comm, Function.iterate_add_apply, f, g]

theorem moveL {M : Machine s} {q q' : Fin (s+1)} (l r : Word)
    (h : M q (right l r).head = some (q', .move .left)) :
    run M (R q l r) (L q' l r) 1 := by
  change (M q (right l r).head).map _ = _
  rw [h]
  change some (⟨q',(right l r).move .left⟩ : Cfg s) = _
  rw [turn_left]
  rfl

theorem moveR {M : Machine s} {q q' : Fin (s+1)} (l r : Word)
    (h : M q (left l r).head = some (q', .move .right)) :
    run M (L q l r) (R q' l r) 1 := by
  change (M q (left l r).head).map _ = _
  rw [h]
  change some (⟨q',(left l r).move .right⟩ : Cfg s) = _
  rw [turn_right]
  rfl

-- Count the first i terminators in the finite control, then enter M.
def embed (i : ℕ) (q : Fin (s+1)) : Fin (i+s+1) := ⟨i+q.val, by omega⟩

def seek (i : ℕ) (M : Machine s) : Machine (i+s) := fun q a =>
  if h : q.val < i then
    if a = some false then some (⟨q.val+1, by omega⟩, .move .right)
    else some (q, .move .right)
  else (M ⟨q.val-i,by omega⟩ a).map (fun p => (embed i p.1,p.2))

theorem seek_step (i : ℕ) (M : Machine s) (q : Fin (s+1)) (a : Option Bool) :
    seek i M (embed i q) a = (M q a).map (fun p => (embed i p.1,p.2)) := by
  have h : ¬ (embed i q).val < i := by simp only [embed]; omega
  simp only [seek,dite_eq_right h]
  have e : (⟨(embed i q).val-i,by simp only [embed]; omega⟩ : Fin (s+1)) = q := by
    apply Fin.ext
    simp only [embed]
    omega
  rw [e]

def countAt (s i j : ℕ) (h : j ≤ i) : Fin (i+s+1) := ⟨j, by omega⟩

theorem cross (M : Machine s) (i j : ℕ) (hj : j < i) (n : ℕ) (l r : Word) :
    run (seek i M) (R (countAt s i j hj.le) l (field n ++ r))
      (R (countAt s i (j+1) hj) ((field n).reverse ++ l) r) (field n).length := by
  induction n generalizing l with
  | zero =>
    have hs : seek i M (countAt s i j hj.le) (some false) =
        some (countAt s i (j+1) hj, .move .right) := by
      simp [seek, countAt, hj]
    change (seek i M (countAt s i j hj.le) (some false)).map _ = _
    rw [hs]
    rfl
  | succ n ih =>
    have hs : seek i M (countAt s i j hj.le) (some true) =
        some (countAt s i j hj.le, .move .right) := by
      simp [seek,countAt,hj]
    have h : run (seek i M)
        (R (countAt s i j hj.le) l (true :: (field n ++ r)))
        (R (countAt s i j hj.le) (true::l) (field n ++ r)) 1 := by
      change (seek i M (countAt s i j hj.le) (some true)).map _ = _
      rw [hs]
      rfl
    have he : field (n+1) = true :: field n := by rw [field,List.replicate_succ]; rfl
    rw [he, List.cons_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.length_cons, Nat.add_comm (field n).length 1]
    exact chain h (ih (true :: l))

theorem seek_fields (M : Machine s) (i : ℕ) (xs : List ℕ) (j : ℕ)
    (hj : j+xs.length = i) (l r : Word) :
    run (seek i M)
      (R (countAt s i j (by omega)) l (xs.flatMap field ++ r))
      (R (embed i (0 : Fin (s+1))) ((xs.flatMap field).reverse ++ l) r)
      (xs.flatMap field).length := by
  induction xs generalizing j l with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hj
    subst j
    rfl
  | cons n xs ih =>
    rw [List.length_cons] at hj
    have h₁ := cross M i j (by omega) n l (xs.flatMap field ++ r)
    have h₂ := ih (j+1) (by omega) ((field n).reverse ++ l)
    rw [List.flatMap_cons, List.append_assoc, List.reverse_append,
      List.append_assoc, List.length_append]
    exact chain h₁ h₂

theorem seek_clean (i : ℕ) (M : Machine s) (xs : List ℕ) (hx : xs.length = i)
    (r y : Word) (t k : ℕ) (z : Cfg s)
    (h : run M (R 0 (xs.flatMap field).reverse r) z k)
    (hh : TM0.step M z = none) (hy : z.Tape = Tape.mk₁ (y.map some))
    (ht : (xs.flatMap field).length + k ≤ t) :
    Clean (seek i M) (xs.flatMap field ++ r) y t := by
  have h₀ := seek_fields M i xs 0 (by omega) [] r
  rw [List.append_nil] at h₀
  have h₁ := sim M (seek i M) (embed i) (by
    intro q a j u hu
    rw [seek_step,hu]
    rfl) _ _ _ h
  have h₂ : run (seek i M)
      (R (embed i (0 : Fin (s+1))) (xs.flatMap field).reverse r) (liftCfg (embed i) z) k := h₁
  refine ⟨_, liftCfg (embed i) z, ht, chain h₀ h₂, ?_, hy⟩
  have hn : M z.q z.Tape.head = none := by
    simpa only [TM0.step,Option.map_eq_none_iff] using hh
  change (seek i M (embed i z.q) z.Tape.head).map _ = none
  rw [seek_step,hn]
  rfl

end Register

namespace Register
open PEqualBQP.UniformLanguages Turing CleanBind

-- Carry a new symbol from the right edge of the prefix to the left,
-- writing the previous carry and picking up the next one on every step.
def carry (b : Bool) : Fin 6 := if b then 2 else 1
def relay (b : Bool) : Fin 6 := if b then 4 else 3

def push (b : Bool) : Machine 5 := fun q a =>
  match q.val with
  | 0 => some (carry b, .move .left)
  | 1 => some (match a with | none => 5 | some d => relay d, .write (some false))
  | 2 => some (match a with | none => 5 | some d => relay d, .write (some true))
  | 3 => some (1, .move .left)
  | 4 => some (2, .move .left)
  | _ => none

theorem carry_run (b d : Bool) (l r : Word) :
    run (push b) (L (carry d) l r) (R 5 [] (l.reverse ++ d::r)) (2*l.length+1) := by
  induction l generalizing d r with
  | nil => cases d <;> rfl
  | cons a l ih =>
    have h : run (push b) (L (carry d) (a::l) r) (L (carry a) l (d::r)) 2 := by
      cases a <;> cases d <;> rfl
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 2*(l.length+1)+1 = 2+(2*l.length+1) by omega]
    exact chain h (ih a (d::r))

theorem push_run (b : Bool) (p r : Word) :
    run (push b) (R 0 p.reverse r) (R 5 [] (p ++ b::r)) (2*p.length+2) := by
  have h : run (push b) (R 0 p.reverse r) (L (carry b) p.reverse r) 1 :=
    moveL _ _ rfl
  have h' := carry_run b b p.reverse r
  rw [List.reverse_reverse, List.length_reverse] at h'
  rw [show 2*p.length+2 = 1+(2*p.length+1) by omega]
  exact chain h h'

-- Pull each prefix bit one place to the right. If keepZero is enabled,
-- a false first symbol denotes an empty unary register and stays untouched.
def pop (keepZero : Bool) : Machine 9 := fun q a =>
  match q.val with
  | 0 => if keepZero && decide (a = some false) then some (9, .move .left)
         else some (1, .move .left)
  | 1 =>
    match a with
    | none => some (5, .move .right)
    | some d => some (if d then 3 else 2, .move .right)
  | 2 => some (4, .write (some false))
  | 3 => some (4, .write (some true))
  | 4 => some (8, .move .left)
  | 5 => some (6, .write none)
  | 6 => some (7, .move .right)
  | 8 => some (1, .move .left)
  | 9 => if a.isSome then some (9, .move .left) else some (7, .move .right)
  | _ => none

theorem pull (z b : Bool) (l r : Word) :
    run (pop z) (R 8 l (b::r)) (R 7 [] (l.reverse ++ r)) (4*l.length+4) := by
  induction l generalizing b r with
  | nil =>
    have he : ListBlank.mk [none] = ListBlank.mk ([] : List (Option Bool)) :=
      Quotient.sound (show BlankRel [none] ([] : List (Option Bool)) from Or.inr ⟨1,rfl⟩)
    have h₀ : run (pop z) (R 8 [] (b::r)) (L 1 [] (b::r)) 1 := moveL _ _ rfl
    have h₁ : run (pop z) (L 1 [] (b::r)) (R 5 [] (b::r)) 1 := moveR _ _ rfl
    have h₂ : run (pop z) (R 5 [] (b::r)) (R 7 [] r) 2 := by
      change some (⟨7,Tape.mk' (ListBlank.mk [none]) (ListBlank.mk (r.map some))⟩ : Cfg 9) = _
      rw [he]
      rfl
    exact chain (i := 2) (j := 2) (chain (i := 1) (j := 1) h₀ h₁) h₂
  | cons a l ih =>
    have h : run (pop z) (R 8 (a::l) (b::r)) (R 8 l (a::a::r)) 4 := by
      cases a <;> rfl
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 4*(l.length+1)+4 = 4+(4*l.length+4) by omega]
    exact chain h (ih a (a::r))

theorem pop_run (z b : Bool) (p r : Word) (h : z = false ∨ b = true) :
    run (pop z) (R 0 p.reverse (b::r)) (R 7 [] (p ++ r)) (4*p.length+4) := by
  have e : tick (pop z) (some (R 0 p.reverse (b::r))) =
      tick (pop z) (some (R 8 p.reverse (b::r))) := by
    rcases h with rfl | rfl
    · rfl
    · cases z <;> rfl
  have hr := pull z b p.reverse r
  rw [List.reverse_reverse, List.length_reverse] at hr
  unfold run at hr ⊢
  rw [Function.iterate_succ_apply] at hr ⊢
  rw [e, hr]

theorem back (l r : Word) :
    run (pop true) (L 9 l r) (R 7 [] (l.reverse ++ r)) (l.length+1) := by
  induction l generalizing r with
  | nil => exact moveR _ _ rfl
  | cons b l ih =>
    have h : run (pop true) (L 9 (b::l) r) (L 9 l (b::r)) 1 := rfl
    rw [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, show l.length+1+1 = 1+(l.length+1) by omega]
    exact chain h (ih (b::r))

theorem keep_run (p r : Word) :
    run (pop true) (R 0 p.reverse (false::r)) (R 7 [] (p ++ false::r)) (p.length+2) := by
  have h : run (pop true) (R 0 p.reverse (false::r)) (L 9 p.reverse (false::r)) 1 :=
    moveL _ _ rfl
  have h' := back p.reverse (false::r)
  rw [List.reverse_reverse, List.length_reverse] at h'
  rw [show p.length+2 = 1+(p.length+1) by omega]
  exact chain h h'

end Register

namespace Register

open PEqualBQP.UniformLanguages Turing CleanBind

theorem insert_clean (i : ℕ) (xs : List ℕ) (hx : xs.length = i) (b : Bool) (r : Word) :
    Clean (seek i (push b)) (xs.flatMap field ++ r) (xs.flatMap field ++ b::r)
      (3*((xs.flatMap field ++ r).length+1)^1) := by
  refine seek_clean i (push b) xs hx r _ _ _ _ (push_run b (xs.flatMap field) r) rfl rfl ?_
  rw [pow_one, List.length_append]
  omega

theorem delete_clean (i : ℕ) (xs : List ℕ) (hx : xs.length = i) (b : Bool) (r : Word) :
    Clean (seek i (pop false)) (xs.flatMap field ++ b::r) (xs.flatMap field ++ r)
      (5*((xs.flatMap field ++ b::r).length+1)^1) := by
  refine seek_clean i (pop false) xs hx (b::r) _ _ _ _
    (pop_run false b (xs.flatMap field) r (Or.inl rfl)) rfl rfl ?_
  rw [pow_one, List.length_append]
  omega

theorem dec_clean (i : ℕ) (xs : List ℕ) (hx : xs.length = i) (m : ℕ) (r : Word) :
    Clean (seek i (pop true)) (xs.flatMap field ++ (field m ++ r))
      (xs.flatMap field ++ (field (m-1) ++ r))
      (5*((xs.flatMap field ++ (field m ++ r)).length+1)^1) := by
  rw [pow_one, List.length_append]
  cases m with
  | zero =>
    refine seek_clean i (pop true) xs hx (false::r) _ _ _ _
      (keep_run (xs.flatMap field) r) rfl rfl ?_
    omega
  | succ m =>
    have he : field (m+1) = true :: field m := by rw [field,List.replicate_succ]; rfl
    rw [he, List.cons_append, Nat.add_sub_cancel]
    refine seek_clean i (pop true) xs hx (true::(field m ++ r)) _ _ _ _
      (pop_run true true (xs.flatMap field) (field m ++ r) (Or.inr rfl)) rfl rfl ?_
    omega

variable {ι : Type}

theorem insert_after (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (b : Bool) (r : ι → Word) :
    PolyClean (fun j => (xs j).flatMap field ++ r j)
      (fun j => (xs j).flatMap field ++ b :: r j) :=
  ⟨i+5, seek i (push b), 3, 1, fun j => insert_clean i (xs j) (hx j) b (r j)⟩

theorem delete_after (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (b : ι → Bool) (r : ι → Word) :
    PolyClean (fun j => (xs j).flatMap field ++ b j :: r j)
      (fun j => (xs j).flatMap field ++ r j) :=
  ⟨i+9, seek i (pop false), 5, 1, fun j => delete_clean i (xs j) (hx j) (b j) (r j)⟩

theorem increment (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (m : ι → ℕ) (r : ι → Word) :
    PolyClean (fun j => (xs j).flatMap field ++ (field (m j) ++ r j))
      (fun j => (xs j).flatMap field ++ (field (m j + 1) ++ r j)) := by
  simpa only [field, List.replicate_succ, List.cons_append] using
    insert_after i xs hx true (fun j => field (m j) ++ r j)

theorem decrement (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (m : ι → ℕ) (r : ι → Word) :
    PolyClean (fun j => (xs j).flatMap field ++ (field (m j) ++ r j))
      (fun j => (xs j).flatMap field ++ (field (m j - 1) ++ r j)) :=
  ⟨i+9, seek i (pop true), 5, 1, fun j => dec_clean i (xs j) (hx j) (m j) (r j)⟩

end Register






namespace CleanLoop

open PEqualBQP.UniformLanguages Turing CleanBind

-- State zero inspects the first symbol before entering the body.
-- Old states are shifted by one. At the old halt an identity write returns to zero.
def loop {s : ℕ} (M : Machine s) : Machine (s+1) := fun q a =>
  Fin.cases
    (if a = some true then some ((0 : Fin (s+1)).succ, .write a) else none)
    (fun r =>
      match M r a with
      | some (j,u) => some (j.succ,u)
      | none => some (0,.write a)) q

def start (s : ℕ) (x : Word) : Cfg (s+1) := TM0.init (x.map some)

theorem guard_false {s : ℕ} (M : Machine s) (x : Word) (h : x.head? ≠ some true) :
    TM0.step (loop M) (start s x) = none := by
  cases x with
  | nil => rfl
  | cons b x =>
    cases b with
    | false => rfl
    | true => exact (h rfl).elim

theorem enter {s : ℕ} (M : Machine s) (x : Word) (h : x.head? = some true) :
    tick (loop M) (some (start s x)) =
      some (liftCfg Fin.succ (TM0.init (x.map some) : Cfg s)) := by
  cases x with
  | nil => cases h
  | cons b x =>
    cases b with
    | false => cases h
    | true => rfl

theorem same_step {s : ℕ} (M : Machine s) (q a j u) (h : M q a = some (j,u)) :
    loop M q.succ a = some (j.succ,u) := by
  simp [loop,h]

theorem return_to_guard {s : ℕ} (M : Machine s) (z : Cfg s) (y : Word)
    (hh : TM0.step M z = none) (hy : z.Tape = Tape.mk₁ (y.map some)) :
    tick (loop M) (some (liftCfg Fin.succ z)) = some (start s y) := by
  have hm : M z.q z.Tape.head = none := by
    simpa only [TM0.step,Option.map_eq_none_iff] using hh
  have h : loop M z.q.succ z.Tape.head = some (0,.write z.Tape.head) := by
    simp [loop,hm]
  change (loop M z.q.succ z.Tape.head).map _ = _
  rw [h]
  change some (⟨0,z.Tape.write z.Tape.head⟩ : Cfg (s+1)) = _
  rw [Tape.write_self,hy]
  rfl

theorem one_round {s : ℕ} (M : Machine s) (x y : Word) (t : ℕ)
    (go : x.head? = some true) (body : Clean M x y t) :
    ∃ k, k ≤ t ∧ (tick (loop M))^[k+2] (some (start s x)) = some (start s y) := by
  obtain ⟨k,z,hk,he,hh,hy⟩ := body
  have run := sim M (loop M) Fin.succ (same_step M) (TM0.init (x.map some)) z k he
  refine ⟨k,hk,?_⟩
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply _ k,
    enter M x go,run,return_to_guard M z y hh hy]

-- The trajectory is a proof witness. The machine never reads k, the time bounds, or x.
theorem traverse {s : ℕ} (M : Machine s) (x : ℕ → Word) (t : ℕ → ℕ) (k : ℕ)
    (go : ∀ i < k, (x i).head? = some true)
    (body : ∀ i < k, Clean M (x i) (x (i+1)) (t i)) :
    ∃ m, m ≤ ∑ i ∈ Finset.range k, (t i + 2) ∧
      (tick (loop M))^[m] (some (start s (x 0))) = some (start s (x k)) := by
  induction k with
  | zero => exact ⟨0,Nat.zero_le _,rfl⟩
  | succ k ih =>
    obtain ⟨m,hm,run⟩ := ih (fun i hi => go i (by omega)) (fun i hi => body i (by omega))
    obtain ⟨l,hl,r⟩ := one_round M (x k) (x (k+1)) (t k) (go k (by omega)) (body k (by omega))
    refine ⟨l+2+m,?_,?_⟩
    · rw [Finset.sum_range_succ]
      omega
    · rw [Function.iterate_add_apply,run,r]

theorem trajectory_sum {s : ℕ} (M : Machine s) (x : ℕ → Word) (t : ℕ → ℕ) (k : ℕ)
    (go : ∀ i < k, (x i).head? = some true)
    (stop : (x k).head? ≠ some true)
    (body : ∀ i < k, Clean M (x i) (x (i+1)) (t i)) :
    Clean (loop M) (x 0) (x k) (∑ i ∈ Finset.range k, (t i + 2)) := by
  obtain ⟨m, hm, run⟩ := traverse M x t k go body
  exact ⟨m,start s (x k),hm,run,guard_false M (x k) stop,rfl⟩

theorem trajectory {s : ℕ} (M : Machine s) (x : ℕ → Word) (k t : ℕ)
    (go : ∀ i < k, (x i).head? = some true)
    (stop : (x k).head? ≠ some true)
    (body : ∀ i < k, Clean M (x i) (x (i+1)) t) :
    Clean (loop M) (x 0) (x k) (k*(t+2)) := by
  simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    using trajectory_sum M x (fun _ => t) k go stop body

theorem clean_mono {s : ℕ} {M : Machine s} {x y : Word} {t t' : ℕ}
    (h : Clean M x y t) (ht : t ≤ t') : Clean M x y t' := by
  obtain ⟨k,z,hk,he,hh,hy⟩ := h
  exact ⟨k,z,le_trans hk ht,he,hh,hy⟩

theorem poly_trajectory {ι : Type} {s : ℕ} (M : Machine s) (x : ι → ℕ → Word)
    (k : ι → ℕ) (c d a p : ℕ)
    (go : ∀ i, ∀ j < k i, (x i j).head? = some true)
    (stop : ∀ i, (x i (k i)).head? ≠ some true)
    (count : ∀ i, k i ≤ c*((x i 0).length+1)^d)
    (body : ∀ i, ∀ j < k i, Clean M (x i j) (x i (j+1)) (a*((x i 0).length+1)^p)) :
    PolyClean (fun i => x i 0) (fun i => x i (k i)) := by
  refine ⟨s+1,loop M,c*(a+2),d+p,fun i => ?_⟩
  apply clean_mono (trajectory M (x i) (k i) _ (go i) (stop i) (body i))
  let n := (x i 0).length + 1
  have hp : 1 ≤ n^p := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have ht : a*n^p + 2 ≤ (a+2)*n^p := by rw [Nat.add_mul]; omega
  calc
    _ ≤ c*n^d * ((a+2)*n^p) := Nat.mul_le_mul (count i) ht
    _ = c*(a+2)*n^(d+p) := by rw [pow_add]; ring

-- Only the configurations actually reached with a true guard need a body specification.
abbrev Edge {ι : Type} (k : ι → ℕ) := {e : ι × ℕ // e.2 < k e.1}

theorem poly_of_bounded_words {ι : Type} (x : ι → ℕ → Word) (k : ι → ℕ)
    (go : ∀ i, ∀ j < k i, (x i j).head? = some true)
    (stop : ∀ i, (x i (k i)).head? ≠ some true)
    (count : ∃ c d : ℕ, ∀ i, k i ≤ c*((x i 0).length+1)^d)
    (width : ∃ b q : ℕ, ∀ i, ∀ j < k i, (x i j).length+1 ≤ b*((x i 0).length+1)^q)
    (body : PolyClean (fun e : Edge k => x e.val.1 e.val.2)
        (fun e : Edge k => x e.val.1 (e.val.2+1))) :
    PolyClean (fun i => x i 0) (fun i => x i (k i)) := by
  obtain ⟨c,d,hcount⟩ := count
  obtain ⟨b,q,hwidth⟩ := width
  obtain ⟨s,M,a,p,hrun⟩ := body
  apply poly_trajectory M x k c d (a*b^p) (q*p) go stop hcount
  intro i j hj
  apply clean_mono (hrun ⟨(i,j),hj⟩)
  calc
    _ ≤ a*(b*((x i 0).length+1)^q)^p :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hwidth i j hj) p)
    _ = a*b^p * ((x i 0).length+1)^(q*p) := by rw [mul_pow,pow_mul,mul_assoc]

end CleanLoop

namespace CleanBranch

open PEqualBQP.UniformLanguages Turing CleanBind

-- A disjoint copy of each machine, with state zero reserved to inspect the input.
def yes {s : ℕ} (r : ℕ) (q : Fin (s+1)) : Fin (s+r+2+1) := ⟨1+q.val,by omega⟩
def no (s : ℕ) {r : ℕ} (q : Fin (r+1)) : Fin (s+r+2+1) := ⟨s+2+q.val,by omega⟩

def branch {s r : ℕ} (M : Machine s) (N : Machine r) : Machine (s+r+2) := fun q a =>
  if ha : q.val = 0 then
    if a = some true then some (yes r (0:Fin (s+1)), .write a)
    else some (no s (0:Fin (r+1)), .write a)
  else if hb : q.val < s+2 then
    (M ⟨q.val-1,by omega⟩ a).map (fun u => (yes r u.1,u.2))
  else (N ⟨q.val-(s+2),by omega⟩ a).map (fun u => (no s u.1,u.2))

theorem on_yes {s r : ℕ} (M : Machine s) (N : Machine r) (q : Fin (s+1)) (a : Option Bool) :
    branch M N (yes r q) a = (M q a).map (fun u => (yes r u.1,u.2)) := by
  have ha : (yes r q).val ≠ 0 := by simp only [yes]; omega
  have hb : (yes r q).val < s+2 := by simp only [yes]; omega
  simp only [branch, dite_eq_right ha, dite_eq_left hb]
  have hq : (⟨(yes r q).val-1,by simp only [yes]; omega⟩ : Fin (s+1)) = q := by
    apply Fin.ext
    simp [yes]
  rw [hq]

theorem on_no {s r : ℕ} (M : Machine s) (N : Machine r) (q : Fin (r+1)) (a : Option Bool) :
    branch M N (no s q) a = (N q a).map (fun u => (no s u.1,u.2)) := by
  have ha : (no s q).val ≠ 0 := by simp only [no]; omega
  have hb : ¬ (no s q).val < s+2 := by simp only [no]; omega
  simp only [branch,dite_eq_right ha,dite_eq_right hb]
  have hq : (⟨(no s q).val-(s+2),by simp only [no]; omega⟩ : Fin (r+1)) = q := by
    apply Fin.ext
    simp [no]
  rw [hq]

theorem dispatch {s n : ℕ} (M : Machine s) (P : Machine n) (f : Fin (s+1) → Fin (n+1))
    (x y : Word) (t : ℕ)
    (start : P 0 (Tape.mk₁ (x.map some)).head =
      some (f 0, .write (Tape.mk₁ (x.map some)).head))
    (next : ∀ q a, P (f q) a = (M q a).map (fun u => (f u.1,u.2)))
    (run : Clean M x y t) : Clean P x y (t+1) := by
  obtain ⟨k,z,hk,he,hh,hy⟩ := run
  have h0 : tick P (some (TM0.init (x.map some))) =
      some (liftCfg f (TM0.init (x.map some) : Cfg s)) := by
    change (P 0 (Tape.mk₁ (x.map some)).head).map _ = _
    rw [start]
    change some (⟨f 0,(Tape.mk₁ (x.map some)).write (Tape.mk₁ (x.map some)).head⟩ : Cfg n) = _
    rw [Tape.write_self]
    rfl
  have h1 := sim M P f (by
    intro q c j u h
    rw [next,h]
    rfl) (TM0.init (x.map some)) z k he
  refine ⟨k+1,liftCfg f z,by omega,?_,?_,hy⟩
  · rw [Function.iterate_succ_apply,h0,h1]
  · have hz : M z.q z.Tape.head = none := by
      simpa only [TM0.step,Option.map_eq_none_iff] using hh
    change (P (f z.q) z.Tape.head).map _ = none
    rw [next,hz]
    rfl

theorem pad_time (n a b p q : ℕ) (hab : a ≤ b) (hpq : p ≤ q) :
    a*(n+1)^p+1 ≤ (b+1)*(n+1)^q := by
  have h1 := Nat.mul_le_mul hab (Nat.pow_le_pow_right (Nat.succ_pos n) hpq)
  have h2 := Nat.one_le_pow q (n+1) (Nat.succ_pos n)
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add h1 h2

theorem by_head {ι : Type} (x y : ι → Word)
    (ht : PolyClean (fun i : {i // (x i).head? = some true} => x i.val) (fun i => y i.val))
    (hf : PolyClean (fun i : {i // (x i).head? ≠ some true} => x i.val) (fun i => y i.val)) :
    PolyClean x y := by
  obtain ⟨s,M,a,p,yesRun⟩ := ht
  obtain ⟨r,N,b,q,noRun⟩ := hf
  refine ⟨s+r+2,branch M N,a+b+1,p+q,fun i => ?_⟩
  by_cases h : (x i).head? = some true
  · apply CleanLoop.clean_mono _ (pad_time (x i).length a (a+b) p (p+q)
      (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    apply dispatch M (branch M N) (yes r) _ _ _ _ (on_yes M N) (yesRun ⟨i,h⟩)
    have he : (Tape.mk₁ ((x i).map some)).head = some true := by
      generalize x i = w at *
      cases w with
      | nil => cases h
      | cons bit w => exact h
    rw [he]
    rfl
  · apply CleanLoop.clean_mono _ (pad_time (x i).length b (a+b) q (p+q)
      (Nat.le_add_left _ _) (Nat.le_add_left _ _))
    apply dispatch N (branch M N) (no s) _ _ _ _ (on_no M N) (noRun ⟨i,h⟩)
    have he : (Tape.mk₁ ((x i).map some)).head ≠ some true := by
      generalize x i = w at *
      cases w with
      | nil => exact h
      | cons bit w => exact h
    simp only [branch, Fin.val_zero,dite_eq_left (rfl : (0:ℕ) = 0),ite_eq_right he]

-- Remove a flag in two steps. Erasing before moving restores the all-blank left tape.
def strip : Machine 2 := fun q _ =>
  match q.val with
  | 0 => some (1,.write none)
  | 1 => some (2,.move .right)
  | _ => none

theorem remove_flag {ι : Type} (b : ι → Bool) (x : ι → Word) :
    PolyClean (fun i => b i :: x i) x := by
  refine ⟨2,strip,2,0,fun i => ?_⟩
  let z : Cfg 2 := ⟨2,Tape.mk₂ [none] ((x i).map some)⟩
  refine ⟨2,z,by simp,rfl,rfl,?_⟩
  have hb : ListBlank.mk ([none] : List (Option Bool)) = ListBlank.mk [] :=
    ListBlank.cons_head_tail (ListBlank.mk [])
  change Tape.mk' (ListBlank.mk [none]) (ListBlank.mk ((x i).map some)) = _
  rw [hb]
  rfl

theorem restrict {ι κ : Type} {x y : ι → Word} (h : PolyClean x y) (f : κ → ι) :
    PolyClean (fun i => x (f i)) (fun i => y (f i)) := by
  obtain ⟨s,M,c,p,run⟩ := h
  exact ⟨s,M,c,p,fun i => run (f i)⟩

end CleanBranch

namespace CleanLoop

open PEqualBQP.UniformLanguages CleanBind CleanBranch

abbrev Reach {ι : Type} (k : ι → ℕ) := {e : ι × ℕ // e.2 ≤ k e.1}

-- Guard checks must be implemented by one machine over all reachable words.
-- Evaluate the guard at the start and after each body execution, including the last.
theorem poly_guarded {ι : Type} (x : ι → ℕ → Word) (k : ι → ℕ) (guard : ι → ℕ → Bool)
    (go : ∀ i, ∀ j < k i, guard i j = true) (stop : ∀ i, guard i (k i) = false)
    (count : ∃ c d : ℕ, ∀ i, k i ≤ c*((x i 0).length+1)^d)
    (width : ∃ b q : ℕ, ∀ i, ∀ j < k i, (x i j).length+1 ≤ b*((x i 0).length+1)^q)
    (body : PolyClean (fun e : Edge k => x e.val.1 e.val.2)
        (fun e : Edge k => x e.val.1 (e.val.2+1)))
    (checker : PolyClean (fun e : Reach k => x e.val.1 e.val.2)
        (fun e => guard e.val.1 e.val.2 :: x e.val.1 e.val.2)) :
    PolyClean (fun i => x i 0) (fun i => x i (k i)) := by
  let y (i : ι) (j : ℕ) : Word := guard i j :: x i j
  have init : PolyClean (fun i => x i 0) (fun i => y i 0) :=
    CleanBranch.restrict checker (fun i => ⟨(i,0), Nat.zero_le _⟩)
  have iter : PolyClean (fun e : Edge k => y e.val.1 e.val.2)
      (fun e => y e.val.1 (e.val.2+1)) :=
    compose_clean
      (remove_flag (fun e : Edge k => guard e.val.1 e.val.2) (fun e => x e.val.1 e.val.2))
      (compose_clean body (CleanBranch.restrict checker
        (fun e : Edge k => ⟨(e.val.1,e.val.2+1),e.property⟩)))
  have done : PolyClean (fun i => y i (k i)) (fun i => x i (k i)) :=
    remove_flag (fun i => guard i (k i)) (fun i => x i (k i))
  refine compose_clean init (compose_clean ?_ done)
  apply poly_of_bounded_words y k _ _ _ _ iter
  · intro i j hj
    simp [y,go i j hj]
  · intro i
    simp [y,stop i]
  · obtain ⟨c,d,hc⟩ := count
    refine ⟨c,d,fun i => le_trans (hc i) ?_⟩
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp [y]) _)
  · obtain ⟨b,q,hb⟩ := width
    refine ⟨b+1,q,fun i j hj => ?_⟩
    rw [show (y i j).length = (x i j).length+1 from rfl]
    exact le_trans (Nat.succ_le_succ (hb i j hj))
      (le_trans (pad_time _ b b q q le_rfl le_rfl)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp [y]) _)))

end CleanLoop

namespace CleanBranch

open PEqualBQP.UniformLanguages CleanBind Register

def remember (b : Bool) : Fin 4 := if b then 2 else 1

-- Start after the last fixed field, remember one bit, rewind, then write only
-- on the blank immediately before the original word.
def readback : Machine 3 := fun q a =>
  match q.val with
  | 0 => some (remember (a.getD false), .move .left)
  | 1 => if a.isSome then some (1,.move .left) else some (3,.write (some false))
  | 2 => if a.isSome then some (2,.move .left) else some (3,.write (some true))
  | _ => none

theorem remember_left (b : Bool) (l r : Word) :
    run readback (L (remember b) l r) (R 3 [] (b :: (l.reverse ++ r))) (l.length+1) := by
  induction l generalizing r with
  | nil => cases b <;> rfl
  | cons v l ih =>
    have h : run readback (L (remember b) (v::l) r) (L (remember b) l (v::r)) 1 := by
      cases b <;> rfl
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.one_add] using Register.chain h (ih (v::r))

theorem readback_run (l r : Word) :
    run readback (R 0 l.reverse r) (R 3 [] (r.headD false :: (l ++ r))) (l.length+2) := by
  have h : run readback (R 0 l.reverse r) (L (remember (r.headD false)) l.reverse r) 1 := by
    apply Register.moveL
    cases r <;> rfl
  have g := remember_left (r.headD false) l.reverse r
  rw [List.reverse_reverse,List.length_reverse] at g
  rw [show l.length+2 = 1+(l.length+1) by omega]
  exact Register.chain h g

theorem peek {ι : Type} (k : ℕ) (l : ι → List ℕ) (rest : ι → Word)
    (hlen : ∀ i, (l i).length = k) :
    PolyClean (fun i => (l i).flatMap field ++ rest i)
      (fun i => (rest i).headD false :: ((l i).flatMap field ++ rest i)) := by
  refine ⟨k+3,seek k readback,2,1,fun i => ?_⟩
  apply seek_clean k readback (l i) (hlen i) (rest i) _ _ _ _
    (readback_run ((l i).flatMap field) (rest i)) rfl rfl
  rw [List.length_append,pow_one]
  omega

end CleanBranch

namespace Register

open PEqualBQP.UniformLanguages CleanBind CleanLoop

variable {ι : Type}

-- The two scratch fields contain the recovery counter and the retained copy.
def layout (p : Word) (a b c : ℕ) (r : Word) : Word :=
  field a ++ (field b ++ (p ++ (field c ++ r)))

theorem drain_step (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (a c : ι → ℕ) (r : ι → Word) :
    PolyClean (fun j => layout ((xs j).flatMap field) (a j) (a j) (c j) (r j))
      (fun j => layout ((xs j).flatMap field) (a j+1) (a j+1) (c j-1) (r j)) := by
  have h₀ := decrement (i+2) (fun j => a j :: a j :: xs j)
    (by intro j; simp [hx]) c r
  have h₁ := increment 1 (fun j => [a j]) (fun _ => rfl) a
    (fun j => (xs j).flatMap field ++ (field (c j-1) ++ r j))
  have h₂ := increment 0 (fun _ => []) (fun _ => rfl) a
    (fun j => field (a j+1) ++ ((xs j).flatMap field ++ (field (c j-1) ++ r j)))
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
    List.append_assoc] at h₀ h₁ h₂
  exact compose_clean (compose_clean h₀ h₁) h₂

theorem refill_step (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (a b c : ι → ℕ) (r : ι → Word) :
    PolyClean (fun j => layout ((xs j).flatMap field) (a j) (b j) (c j) (r j))
      (fun j => layout ((xs j).flatMap field) (a j-1) (b j) (c j+1) (r j)) := by
  have h₀ := increment (i+2) (fun j => a j :: b j :: xs j)
    (by intro j; simp [hx]) c r
  have h₁ := decrement 0 (fun _ => []) (fun _ => rfl) a
    (fun j => field (b j) ++ ((xs j).flatMap field ++ (field (c j+1) ++ r j)))
  simp only [List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_assoc] at h₀ h₁
  exact compose_clean h₀ h₁

def drain (p r : Word) (m j : ℕ) : Word := layout p j j (m-j) r

def refill (p r : Word) (m j : ℕ) : Word := layout p (m-j) m j r

theorem drain_body (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (m : ι → ℕ) (r : ι → Word) :
    PolyClean (fun e : Edge m => drain ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) e.val.2)
      (fun e => drain ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) (e.val.2+1)) := by
  simpa only [drain, Nat.sub_sub] using
    drain_step i (fun e : Edge m => xs e.val.1) (fun e => hx e.val.1)
      (fun e => e.val.2) (fun e => m e.val.1 - e.val.2) (fun e => r e.val.1)

theorem refill_body (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (m : ι → ℕ) (r : ι → Word) :
    PolyClean (fun e : Edge m => refill ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) e.val.2)
      (fun e => refill ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) (e.val.2+1)) := by
  simpa only [refill, Nat.sub_sub] using
    refill_step i (fun e : Edge m => xs e.val.1) (fun e => hx e.val.1)
      (fun e => m e.val.1 - e.val.2) (fun e => m e.val.1) (fun e => e.val.2) (fun e => r e.val.1)

theorem positive_field (n : ℕ) (hn : 0 < n) (r : Word) :
    (field n ++ r).head? = some true := by
  cases n with
  | zero => omega
  | succ n => rw [field, List.replicate_succ]; rfl

theorem restore (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (m : ι → ℕ) (r : ι → Word) :
    PolyClean (fun j => layout ((xs j).flatMap field) (m j) (m j) 0 (r j))
      (fun j => layout ((xs j).flatMap field) 0 (m j) (m j) (r j)) := by
  have h : PolyClean
      (fun j => refill ((xs j).flatMap field) (r j) (m j) 0)
      (fun j => refill ((xs j).flatMap field) (r j) (m j) (m j)) := by
    refine poly_of_bounded_words (fun j => refill ((xs j).flatMap field) (r j) (m j)) m
      ?_ ?_ ?_ ?_ (refill_body i xs hx m r)
    · intro j t ht
      exact positive_field (m j - t) (by omega) _
    · intro j
      simp only [refill,layout,Nat.sub_self]
      exact fun h => Bool.false_ne_true (Option.some.inj h)
    · refine ⟨1, 1, fun j => ?_⟩
      simp only [refill, layout, field, List.length_append, List.length_replicate, one_mul, pow_one]
      omega
    · refine ⟨1, 1, fun j t ht => ?_⟩
      simp only [refill, layout, field, List.length_append, List.length_replicate, one_mul, pow_one]
      omega
  simpa only [refill,Nat.sub_zero,Nat.sub_self] using h

end Register

namespace Register

open PEqualBQP.UniformLanguages CleanBind CleanLoop

variable {ι : Type}

theorem duplicate (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (m : ι → ℕ) (r : ι → Word) :
    PolyClean (fun j => layout ((xs j).flatMap field) 0 0 (m j) (r j))
      (fun j => layout ((xs j).flatMap field) (m j) (m j) 0 (r j)) := by
  let guard (j : ι) (t : ℕ) := (field (m j-t) ++ r j).headD false
  have h : PolyClean
      (fun j => drain ((xs j).flatMap field) (r j) (m j) 0)
      (fun j => drain ((xs j).flatMap field) (r j) (m j) (m j)) := by
    refine poly_guarded (fun j => drain ((xs j).flatMap field) (r j) (m j)) m guard
      ?_ ?_ ?_ ?_ (drain_body i xs hx m r) ?_
    · intro j t ht
      have hp := positive_field (m j - t) (by omega) (r j)
      unfold guard
      revert hp
      cases (field (m j - t) ++ r j) <;> simp
    · intro j
      simp only [guard, Nat.sub_self]
      rfl
    · refine ⟨1, 1, fun j => ?_⟩
      simp only [drain, layout, field, List.length_append, List.length_replicate, one_mul, pow_one]
      omega
    · refine ⟨2, 1, fun j t ht => ?_⟩
      simp only [drain, layout, field, List.length_append, List.length_replicate, pow_one]
      omega
    · simpa only [drain, layout, guard, List.flatMap_cons, List.append_assoc] using
        CleanBranch.peek (i+2) (fun e : Reach m => e.val.2 :: e.val.2 :: xs e.val.1)
          (fun e => field (m e.val.1 - e.val.2) ++ r e.val.1)
          (by intro e; simp [hx])
  simpa only [drain, Nat.sub_zero, Nat.sub_self] using h

-- The first loop splits the chosen counter into two scratch registers.
-- The second restores it from the leftmost register and leaves the copy in place.
theorem copy (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (m : ι → ℕ) (r : ι → Word) :
    PolyClean (fun j => (xs j).flatMap field ++ (field (m j) ++ r j))
      (fun j => field (m j) ++ ((xs j).flatMap field ++ (field (m j) ++ r j))) := by
  let x (j : ι) := (xs j).flatMap field ++ (field (m j) ++ r j)
  have setup : PolyClean x (fun j => layout ((xs j).flatMap field) 0 0 (m j) (r j)) :=
    compose_clean (insert_after 0 (fun _ => []) (fun _ => rfl) false x)
      (insert_after 0 (fun _ => []) (fun _ => rfl) false (fun j => false :: x j))
  have finish := CleanBranch.remove_flag (fun _ => false) (fun j => field (m j) ++ x j)
  exact compose_clean setup (compose_clean (duplicate i xs hx m r)
    (compose_clean (restore i xs hx m r) finish))

end Register



namespace CounterLang
open PEqualBQP.UniformLanguages CleanBind

variable {ι : Type}

def enc (v : Env) (w : Word) : Word := v.flatMap field ++ w

structure Frame (v r : ι → Env) (d : ℕ) : Prop where
  size : ∀ i, (r i).length = d
  lookup : ∀ j, ∃ k : ℕ, ∀ i, read j (v i) = read k (r i)
  width : ∀ i, ((v i).flatMap field).length ≤ ((r i).flatMap field).length

def Eval (f : Env → ℕ) : Prop :=
  ∀ {ι : Type} {v r : ι → Env} {d : ℕ}, Frame v r d → ∀ w : ι → Word,
    PolyClean (fun i => enc (r i) (w i))
      (fun i => field (f (v i)) ++ enc (r i) (w i))

def Writes (g : Env → Word) : Prop :=
  ∀ {ι : Type} {v r : ι → Env} {d : ℕ}, Frame v r d → ∀ w : ι → Word,
    PolyClean (fun i => enc (r i) (w i))
      (fun i => enc (r i) (g (v i) ++ w i))

theorem Frame.pre {v r : ι → Env} {d} (h : Frame v r d) (m : ι → ℕ) :
    Frame v (fun i => m i :: r i) (d+1) := by
  refine ⟨fun i => by simp [h.size],fun j => ?_,fun i => ?_⟩
  · obtain ⟨k,hk⟩ := h.lookup j
    exact ⟨k+1,hk⟩
  · simp only [List.flatMap_cons,List.length_append]
    exact (h.width i).trans (Nat.le_add_left _ _)

theorem Frame.extend {v r : ι → Env} {d} (h : Frame v r d) (m : ι → ℕ) :
    Frame (fun i => m i :: v i) (fun i => m i :: r i) (d+1) := by
  refine ⟨(h.pre m).size,fun j => ?_,fun i => ?_⟩
  · cases j with
    | zero => exact ⟨0,fun i => rfl⟩
    | succ j => exact (h.pre m).lookup j
  · simp only [List.flatMap_cons,List.length_append]
    exact Nat.add_le_add_left (h.width i) _

theorem Frame.pull {v r : ι → Env} {d} (h : Frame v r d) {J : Type} (p : J → ι) :
    Frame (v ∘ p) (r ∘ p) d := by
  refine ⟨fun j => h.size (p j),fun i => ?_,fun j => h.width (p j)⟩
  obtain ⟨k,hk⟩ := h.lookup i
  exact ⟨k,fun j => hk (p j)⟩

end CounterLang
namespace CounterLang
open PEqualBQP.UniformLanguages CleanBind CleanLoop

variable {ι : Type}

theorem markLen (m : ℕ) : (field m).length = m+1 := by simp [field]

theorem pushConst (n : ℕ) (w : ι → Word) :
    PolyClean w (fun i => field n ++ w i) := by
  simpa only [List.append_nil] using ComposedGenerators.clean_wrap w (field n) []

theorem shiftDown (n : ι → ℕ) (w : ι → Word) :
    PolyClean (fun i => field (n i) ++ w i) (fun i => field (n i - 1) ++ w i) :=
  Register.decrement 0 (fun _ => []) (fun _ => rfl) n w

theorem countdown (k : ι → ℕ) (r : ι → ℕ → Word)
    (width : ∃ b q : ℕ, ∀ i, ∀ j < k i, (r i j).length ≤ b*(k i+(r i 0).length+1)^q)
    (step : PolyClean (fun e : Edge k => field (k e.val.1 - e.val.2) ++ r e.val.1 e.val.2)
        (fun e => field (k e.val.1 - e.val.2) ++ r e.val.1 (e.val.2+1))) :
    PolyClean (fun i => field (k i) ++ r i 0) (fun i => r i (k i)) := by
  let x := fun i j => field (k i - j) ++ r i j
  have run : PolyClean (fun i => x i 0) (fun i => x i (k i)) := by
    apply poly_of_bounded_words x k
    · intro i j hj
      have e : k i - j = (k i - (j+1))+1 := by omega
      simp [x,e,field,List.replicate_succ]
    · intro i
      simp [x,field]
    · refine ⟨1,1,fun i => ?_⟩
      simp only [x,List.length_append,markLen,pow_one,one_mul]
      omega
    · obtain ⟨b,q,h⟩ := width
      refine ⟨b+1,max q 1,fun i j hj => ?_⟩
      simp only [x,List.length_append,markLen,Nat.sub_zero]
      have pos : 1 ≤ k i+1+(r i 0).length+1 := by omega
      have h1 := Nat.mul_le_mul_left b
        (Nat.pow_le_pow_left (show k i+(r i 0).length+1 ≤ k i+1+(r i 0).length+1 by omega) q)
      have h2 := Nat.mul_le_mul_left b (Nat.pow_le_pow_right pos (le_max_left q 1))
      have h3 := Nat.pow_le_pow_right pos (le_max_right q 1)
      rw [pow_one] at h3
      rw [Nat.add_mul,one_mul]
      have h4 := h i j hj
      omega
    · simpa only [x,Nat.sub_sub] using (compose_clean step
        (shiftDown (fun e : Edge k => k e.val.1 - e.val.2)
          (fun e => r e.val.1 (e.val.2+1))))
  simp only [x,Nat.sub_self,Nat.sub_zero] at run
  exact compose_clean run (Register.delete_after 0 (fun _ => []) (fun _ => rfl)
    (fun _ => false) (fun i => r i (k i)))

theorem ignoreStep (x : ι → Word) : PolyClean x x := by
  simpa using ComposedGenerators.clean_wrap x [] []

theorem wipe (k : ι → ℕ) (x : ι → Word) : PolyClean (fun i => field (k i) ++ x i) x := by
  apply countdown k (fun i _ => x i)
  · exact ⟨1,1,fun i j _ => by rw [pow_one,one_mul];omega⟩
  · exact ignoreStep _

end CounterLang

namespace CounterLang
open PEqualBQP.UniformLanguages CleanBind CleanLoop
variable {ι : Type}

theorem evalVar (j : ℕ) : Eval (read j) := by
  intro ι v r d h w
  obtain ⟨k,hk⟩ := h.lookup j
  simp only [hk]
  by_cases p : k < d
  · have lt (i : ι) : k < (r i).length := by rw [h.size]; exact p
    have len (i : ι) : ((r i).take k).length = k := by
      rw [List.length_take,min_eq_left (lt i).le]
    have e (i : ι) : enc (r i) (w i) =
        ((r i).take k).flatMap field ++
          (field (read k (r i)) ++ enc ((r i).drop (k+1)) (w i)) := by
      have e' := List.take_append_drop k (r i)
      rw [List.drop_eq_getElem_cons (lt i)] at e'
      have E := congrArg (fun t => enc t (w i)) e'.symm
      simpa only [enc,List.flatMap_append,List.flatMap_cons,List.append_assoc,read,
        List.getElem?_eq_getElem (lt i),Option.getD_some] using E
    simp only [e]
    exact Register.copy k (fun i => (r i).take k) len (fun i => read k (r i))
      (fun i => enc ((r i).drop (k+1)) (w i))
  · have e (i : ι) : read k (r i) = 0 := by
      have l : (r i).length ≤ k := by rw [h.size];omega
      simp [read,List.getElem?_eq_none l]
    simp only [e]
    exact pushConst 0 _

theorem sumPair (a b : ι → ℕ) (w : ι → Word) :
    PolyClean (fun i => field (b i) ++ (field (a i) ++ w i))
      (fun i => field (a i+b i) ++ w i) := by
  apply countdown b (fun i j => field (a i + j) ++ w i)
  · refine ⟨1,1,fun i j hj => ?_⟩
    simp only [List.length_append,markLen,pow_one,one_mul]
    omega
  · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Nat.add_assoc] using
      Register.increment 1 (fun e : Edge b => [b e.val.1 - e.val.2]) (fun _ => rfl)
        (fun e => a e.val.1 + e.val.2) (fun e => w e.val.1)

theorem diffPair (a b : ι → ℕ) (w : ι → Word) :
    PolyClean (fun i => field (b i) ++ (field (a i) ++ w i))
      (fun i => field (a i-b i) ++ w i) := by
  apply countdown b (fun i j => field (a i - j) ++ w i)
  · refine ⟨1,1,fun i j _ => ?_⟩
    simp only [List.length_append,markLen,pow_one,one_mul]
    omega
  · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Nat.sub_sub] using
      Register.decrement 1 (fun e : Edge b => [b e.val.1 - e.val.2]) (fun _ => rfl)
        (fun e => a e.val.1 - e.val.2) (fun e => w e.val.1)

theorem Eval.bin {f g} (h : Eval f) (q : Eval g) (op : ℕ → ℕ → ℕ)
    (two : ∀ {J : Type} (a b : J → ℕ) (w : J → Word),
      PolyClean (fun i => field (b i) ++ (field (a i) ++ w i))
        (fun i => field (op (a i) (b i)) ++ w i)) :
    Eval (fun v => op (f v) (g v)) := by
  intro ι v r d t w
  let a := fun i => f (v i)
  let b := fun i => g (v i)
  have hq := q (t.pre a) w
  simp only [enc,List.flatMap_cons,List.append_assoc] at hq
  exact compose_clean (compose_clean (h t w) hq) (two a b (fun i => enc (r i) (w i)))

theorem fieldHead (n : ℕ) (x : Word) : (field n ++ x).head? = some true ↔ 0 < n := by
  cases n with
  | zero => simp [field]
  | succ n => simp [field,List.replicate_succ]

theorem Eval.branch {a b f g} (ha : Eval a) (hb : Eval b) (hf : Eval f) (hg : Eval g) :
    Eval (fun v => if a v < b v then f v else g v) := by
  intro ι v r d t w
  let m := fun i => b (v i) - a (v i)
  let x := fun i => enc (r i) (w i)
  let z := fun i => field (m i) ++ x i
  have first : PolyClean x z := (Eval.bin hb ha Nat.sub diffPair) t w
  refine compose_clean first (CleanBranch.by_head z _ ?_ ?_)
  · let J := {i // (z i).head? = some true}
    have he (i : J) : a (v i.val) < b (v i.val) := Nat.sub_pos_iff_lt.mp
      ((fieldHead (m i.val) (x i.val)).mp i.property)
    simp only [he,ite_true]
    exact compose_clean (wipe (fun i : J => m i.val) (fun i => x i.val))
      (hf (t.pull (fun i : J => i.val)) (fun i => w i.val))
  · let J := {i // (z i).head? ≠ some true}
    have he (i : J) : ¬ a (v i.val) < b (v i.val) := fun hl => i.property
      ((fieldHead (m i.val) (x i.val)).mpr (Nat.sub_pos_of_lt hl))
    simp only [he,ite_false]
    exact compose_clean (wipe (fun i : J => m i.val) (fun i => x i.val))
      (hg (t.pull (fun i : J => i.val)) (fun i => w i.val))

end CounterLang

namespace CounterLang
open PEqualBQP.UniformLanguages CleanBind CleanLoop

variable {ι : Type}

/-- Add the multiplicand to the accumulator without changing either live counter. -/
private theorem accumulate (a t z : ι → ℕ) (w : ι → Word) :
    PolyClean (fun i => field (t i) ++ (field (a i) ++ (field (z i) ++ w i)))
      (fun i => field (t i) ++ (field (a i) ++ (field (z i + a i) ++ w i))) := by
  let r := fun i j => field (t i) ++ (field (a i) ++ (field (z i + j) ++ w i))
  have duplicate : PolyClean (fun i => r i 0) (fun i => field (a i) ++ r i 0) := by
    simpa only [r, Nat.add_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      Register.copy 1 (fun i => [t i]) (fun _ => rfl) a (fun i => field (z i) ++ w i)
  refine compose_clean duplicate (countdown a r ?_ ?_)
  · refine ⟨1, 1, fun i j hj => ?_⟩
    simp only [r, List.length_append, markLen, pow_one, one_mul]
    omega
  · simpa only [r, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
      Nat.add_assoc] using
      Register.increment 3 (fun e : Edge a =>
        [a e.val.1 - e.val.2, t e.val.1, a e.val.1]) (fun _ => rfl)
        (fun e => z e.val.1 + e.val.2) (fun e => w e.val.1)

/-- Multiply the first two unary fields. The remaining word is arbitrary. -/
theorem product (a b : ι → ℕ) (w : ι → Word) :
    PolyClean (fun i => field (b i) ++ (field (a i) ++ w i))
      (fun i => field (a i * b i) ++ w i) := by
  let r := fun i j => field (a i) ++ (field (a i * j) ++ w i)
  have setup : PolyClean (fun i => field (b i) ++ (field (a i) ++ w i))
      (fun i => field (b i) ++ r i 0) := by
    simpa only [r, Nat.mul_zero, show field 0 = [false] from rfl, List.cons_append, List.nil_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc] using
      Register.insert_after 2 (fun i => [b i, a i]) (fun _ => rfl) false w
  refine compose_clean setup (compose_clean (countdown b r ?_ ?_)
    (wipe a (fun i => field (a i * b i) ++ w i)))
  · refine ⟨2, 2, fun i j hj => ?_⟩
    simp only [r, List.length_append, markLen, Nat.mul_zero]
    let N := b i + (a i + 1 + (0 + 1 + (w i).length)) + 1
    have bound : a i * j ≤ N ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by unfold N; omega) (by unfold N; omega)
    have linear : N ≤ N ^ 2 := Nat.le_self_pow (by decide) _
    unfold N at bound linear
    omega
  · simpa only [r, Nat.mul_succ] using
      accumulate (fun e : Edge b => a e.val.1) (fun e => b e.val.1 - e.val.2)
        (fun e => a e.val.1 * e.val.2) (fun e => w e.val.1)

end CounterLang
namespace CounterLang
open PEqualBQP.UniformLanguages CleanBind CleanLoop

private theorem enc_cons (m : ℕ) (r : Env) (w : Word) :
    enc (m::r) w = field m ++ enc r w := by
  simp only [enc, List.flatMap_cons, List.append_assoc]

-- The counter goes in front of the register frame. Prepend the zero terminator
-- after that frame, then add a one there in each iteration.
theorem write_field {f : Env → ℕ} (ev : Eval f) : Writes (fun v => field (f v)) := by
  intro ι v r d h w
  let k := fun i => f (v i)
  let x := fun i (j : ℕ) => enc (r i) (field j ++ w i)
  have zero : PolyClean (fun i => field (k i) ++ enc (r i) (w i))
      (fun i => field (k i) ++ x i 0) := by
    have e := Register.insert_after (d+1) (fun i => k i :: r i)
      (fun i => by simp [h.size]) false w
    simpa only [x, enc, List.flatMap_cons, List.append_assoc,
      show field 0 = [false] from rfl, List.singleton_append] using e
  have width : ∃ b q : ℕ, ∀ i, ∀ j < k i,
      (x i j).length ≤ b*(k i+(x i 0).length+1)^q := by
    refine ⟨1,1,fun i j hj => ?_⟩
    simp only [x, enc, List.length_append, markLen, pow_one, one_mul]
    omega
  have step : PolyClean
      (fun e : Edge k => field (k e.val.1 - e.val.2) ++ x e.val.1 e.val.2)
      (fun e => field (k e.val.1 - e.val.2) ++ x e.val.1 (e.val.2+1)) := by
    have inc := Register.increment (d+1)
      (fun e : Edge k => (k e.val.1 - e.val.2) :: r e.val.1)
      (fun e => by simp [h.size]) (fun e => e.val.2) (fun e => w e.val.1)
    simpa only [x, enc, List.flatMap_cons, List.append_assoc] using inc
  exact compose_clean (ev h w) (compose_clean zero (countdown k x width step))
theorem Print.writes {g} (hg : Print g) (numbers : ∀ f, Num f → Eval f) : Writes g := by
  induction hg with
  | fieldOf hf => exact write_field (numbers _ hf)
  | nil =>
    intro ι v r d h w
    exact ignoreStep _
  | @append f g _ _ left right =>
    intro ι v r d h w
    simpa only [List.append_assoc] using
      compose_clean (right h w) (left h (fun i => g (v i) ++ w i))
end CounterLang




namespace CounterLang
open PEqualBQP.UniformLanguages CleanBind

theorem evaluate (f : Env → ℕ) (hf : Num f) : Eval f := by
  induction hf with
  | const n => intro ι v r d h w; exact pushConst n _
  | var j => exact evalVar j
  | add _ _ a b => exact a.bin b Nat.add sumPair
  | sub _ _ a b => exact a.bin b Nat.sub diffPair
  | mul _ _ a b => exact a.bin b Nat.mul product
  | cond _ _ _ _ a b c d => exact a.branch b c d

end CounterLang

namespace Gap
open PEqualBQP.UniformLanguages Turing CleanBind
def gap (u : Word) (m : ℕ) (w : Word) : List (Option Bool) :=
  u.map some ++ List.replicate m none ++ w.map some
def Run {s : ℕ} (M : Machine s) (a b : List (Option Bool)) (t : ℕ) : Prop :=
  ∃ (k : ℕ) (z : CleanBind.Cfg s), k ≤ t ∧ (CleanBind.tick M)^[k] (some (TM0.init a)) = some z ∧
    TM0.step M z = none ∧ z.Tape = Tape.mk₁ b
end Gap



namespace Gap
open PEqualBQP.UniformLanguages CleanBind CleanLoop
variable {ι : Type}

theorem append_flag (b : ι → Bool) (x : ι → Word) (f : Bool → Word) :
    PolyClean (fun i => b i :: x i) (fun i => x i ++ f (b i)) := by
  refine CleanBranch.by_head _ _ ?_ ?_
  · let J := {i // (b i :: x i).head? = some true}
    have hb (e : J) : b e.val = true := Option.some.inj e.property
    simp only [hb]
    exact compose_clean (CleanBranch.remove_flag (fun _ => true) (fun e : J => x e.val))
      (ComposedGenerators.clean_wrap _ [] (f true))
  · let J := {i // (b i :: x i).head? ≠ some true}
    have hb (e : J) : b e.val = false := Bool.eq_false_iff.mpr fun he =>
      e.property (congrArg some he)
    simp only [hb]
    exact compose_clean (CleanBranch.remove_flag (fun _ => false) (fun e : J => x e.val))
      (ComposedGenerators.clean_wrap _ [] (f false))

theorem walk_step (k : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = k)
    (b : ι → Bool) (r : ι → Word) (f : Bool → Word) :
    PolyClean (fun i => (l i).flatMap field ++ b i :: r i)
      (fun i => (l i).flatMap field ++ (r i ++ f (b i))) := by
  have hp := CleanBranch.peek k l (fun i => b i :: r i) hl
  have ha := append_flag b (fun i => (l i).flatMap field ++ b i :: r i) f
  simp only [List.append_assoc,List.cons_append] at ha
  exact compose_clean hp (compose_clean ha
    (Register.delete_after k l hl b (fun i => r i ++ f (b i))))

theorem walk (k : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = k)
    (x w : ι → Word) (f : Bool → Word) :
    PolyClean (fun i => field (x i).length ++ ((l i).flatMap field ++ (x i ++ w i)))
      (fun i => (l i).flatMap field ++ (w i ++ (x i).flatMap f)) := by
  let n (i : ι) := (x i).length
  let tape (i : ι) (j : ℕ) :=
    (l i).flatMap field ++ ((x i).drop j ++ (w i ++ ((x i).take j).flatMap f))
  have width : ∃ b q : ℕ, ∀ i, ∀ j < n i, (tape i j).length ≤ b*(n i+(tape i 0).length+1)^q := by
    let B := (f true).length + (f false).length
    have bound (s : Word) : (s.flatMap f).length ≤ B*s.length := by
      induction s with
      | nil => simp
      | cons b s ih =>
        rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
        have : (f b).length ≤ B := by cases b <;> unfold B <;> omega
        omega
    refine ⟨B+1,1,fun i j hj => ?_⟩
    have hb := (bound ((x i).take j)).trans
      (Nat.mul_le_mul_left B (show ((x i).take j).length ≤ n i+(tape i 0).length+1 by
        rw [List.length_take]; omega))
    rw [pow_one,Nat.add_mul,one_mul]
    simp only [tape,n,List.drop_zero,List.take_zero,List.flatMap_nil,List.append_nil,
      List.length_append,List.length_drop] at hb ⊢
    omega
  have step : PolyClean (fun e : Edge n => field (n e.val.1 - e.val.2) ++ tape e.val.1 e.val.2)
      (fun e => field (n e.val.1 - e.val.2) ++ tape e.val.1 (e.val.2+1)) := by
    let bit (e : Edge n) := (x e.val.1)[e.val.2]'e.property
    have hd (e : Edge n) : (x e.val.1).drop e.val.2 =
        bit e :: (x e.val.1).drop (e.val.2+1) :=
      List.drop_eq_getElem_cons e.property
    have ht (e : Edge n) : (x e.val.1).take (e.val.2+1) =
        (x e.val.1).take e.val.2 ++ [bit e] :=
      List.take_succ_eq_append_getElem e.property
    have h := walk_step (k+1)
      (fun e : Edge n => (n e.val.1 - e.val.2) :: l e.val.1)
      (fun e => by simp [hl]) bit
      (fun e => (x e.val.1).drop (e.val.2+1) ++
        (w e.val.1 ++ ((x e.val.1).take e.val.2).flatMap f)) f
    simpa only [tape,hd,ht,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc,List.cons_append] using h
  simpa only [tape,n,List.drop_zero,List.take_zero,List.flatMap_nil,List.append_nil,
    List.drop_length,List.take_length,List.nil_append] using CounterLang.countdown n tape width step

end Gap




namespace Gap
open PEqualBQP.UniformLanguages CleanBind CounterLang
variable {ι : Type}

theorem wipe_regs (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d) (w : ι → Word) :
    PolyClean (fun i => enc (l i) (w i)) w := by
  induction d generalizing l with
  | zero =>
    have he (i : ι) : l i = [] := List.length_eq_zero_iff.mp (hl i)
    simp only [he,enc,List.flatMap_nil,List.nil_append]
    exact ignoreStep w
  | succ d ih =>
    have he (i : ι) : enc (l i) (w i) =
        field ((l i).headD 0) ++ enc (l i).tail (w i) := by
      have hs := hl i
      cases h : l i with
      | nil => simp [h] at hs
      | cons a r => simp [enc]
    simp only [he]
    exact compose_clean (wipe (fun i => (l i).headD 0) (fun i => enc (l i).tail (w i)))
      (ih (fun i => (l i).tail) (fun i => by simp [hl]))

theorem print_regs (fs : List (Env → ℕ)) (h : ∀ f ∈ fs, Num f) :
    Print (fun v => (fs.map (fun f => f v)).flatMap field) := by
  induction fs with
  | nil => exact Print.nil
  | cons f fs ih =>
    exact (Print.fieldOf (h f List.mem_cons_self)).append
      (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)))

theorem regs (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d) (w : ι → Word)
    (fs : List (Env → ℕ)) (h : ∀ f ∈ fs, Num f) :
    PolyClean (fun i => enc (l i) (w i))
      (fun i => enc (fs.map (fun f => f (l i))) (w i)) := by
  have frame : Frame l l d := ⟨hl,fun j => ⟨j,fun _ => rfl⟩,fun _ => le_rfl⟩
  have hw := wipe_regs d l hl (fun i => enc (fs.map (fun f : Env → ℕ => f (l i))) (w i))
  exact compose_clean ((print_regs fs h).writes evaluate frame w) hw

end Gap




namespace Gap.Head
open PEqualBQP.UniformLanguages Turing
open Register (chain)

abbrev State := Fin 15
abbrev Config := TM0.Cfg (Option Bool) State
abbrev Strip := List (Option Bool)

def tag (b : Bool) (q₀ q₁ : State) : State := if b then q₁ else q₀

-- State 5 reads the first unprocessed bit. A single blank
-- separates it from the unary length and the processed prefix.
def M : Machine 14 := fun q a =>
  match q.val with
  | 0 => some (1, .move .left)
  | 1 => some (2, .move .left)
  | 2 => some (3, .write (some false))
  | 3 => some (4, .move .right)
  | 4 => some (5, .move .right)
  | 5 =>
    match a with
    | none => some (12, .move .left)
    | some b => some (tag b 6 7, .write none)
  | 6 => some (8, .move .left)
  | 7 => some (9, .move .left)
  | 8 => some (10, .write (some false))
  | 9 => some (10, .write (some true))
  | 10 => if a.isSome then some (10, .move .left) else some (11, .write (some true))
  | 11 => if a.isSome then some (11, .move .right) else some (5, .move .right)
  | 12 => some (13, .move .left)
  | 13 => if a.isSome then some (13, .move .left) else some (14, .move .right)
  | _ => none

def B (w : Word) : Strip := w.map some

theorem bytes_append (u v : Word) : B (u ++ v) = B u ++ B v :=
  List.map_append

theorem bytes_cons (b : Bool) (u : Word) : B (b::u) = some b :: B u := rfl

def right (l r : Strip) : Tape (Option Bool) := Tape.mk₂ l r

def left (l r : Strip) : Tape (Option Bool) :=
  ⟨(ListBlank.mk l).head, (ListBlank.mk l).tail, ListBlank.mk r⟩

theorem turn_left (l r : Strip) : (right l r).move .left = left l r := by
  simp only [right, left, Tape.mk₂, Tape.move, Tape.mk', ListBlank.cons_head_tail]

theorem turn_right (l r : Strip) : (left l r).move .right = right l r := by
  rw [← turn_left, Tape.move_left_right]

def R (q : State) (l r : Strip) : Config := ⟨q, right l r⟩
def L (q : State) (l r : Strip) : Config := ⟨q, left l r⟩
abbrev run := Register.run M

theorem trim (q : State) (l r : Strip) (n : ℕ) :
    R q l (r ++ List.replicate n none) = R q l r := by
  have h : ListBlank.mk r = ListBlank.mk (r ++ List.replicate n none) :=
    Quotient.sound (show BlankRel r (r ++ List.replicate n none) from Or.inl ⟨n,rfl⟩)
  unfold R right Tape.mk₂
  rw [← h]

theorem moveL {q q' : State} (l r : Strip)
    (h : M q (right l r).head = some (q', .move .left)) :
    run (R q l r) (L q' l r) 1 := by
  change (M q (right l r).head).map _ = _
  rw [h]
  change some (⟨q',(right l r).move .left⟩ : Config) = _
  rw [turn_left]
  rfl

theorem moveR {q q' : State} (l r : Strip)
    (h : M q (left l r).head = some (q', .move .right)) :
    run (L q l r) (R q' l r) 1 := by
  change (M q (left l r).head).map _ = _
  rw [h]
  change some (⟨q',(left l r).move .right⟩ : Config) = _
  rw [turn_right]
  rfl

theorem scanL (q : State) (u : Word) (l r : Strip)
    (h : ∀ b : Bool, M q (some b) = some (q, .move .left)) :
    run (L q (B u ++ l) r) (L q l (B u.reverse ++ r)) u.length := by
  induction u generalizing r with
  | nil => rfl
  | cons b u ih =>
    have hs : run (L q (B (b::u) ++ l) r) (L q (B u ++ l) (some b::r)) 1 := by
      change (M q (some b)).map _ = _
      rw [h]
      rfl
    simpa only [List.reverse_cons, bytes_append, List.append_assoc, List.length_cons,
      Nat.one_add, show B [b] = [some b] from rfl, List.singleton_append]
      using chain hs (ih (some b::r))

theorem scanR (q : State) (u : Word) (l r : Strip)
    (h : ∀ b : Bool, M q (some b) = some (q, .move .right)) :
    run (R q l (B u ++ r)) (R q (B u.reverse ++ l) r) u.length := by
  induction u generalizing l with
  | nil => rfl
  | cons b u ih =>
    have hs : run (R q l (B (b::u) ++ r)) (R q (some b::l) (B u ++ r)) 1 := by
      change (M q (some b)).map _ = _
      rw [h]
      rfl
    simpa only [List.reverse_cons, bytes_append, List.append_assoc, List.length_cons,
      Nat.one_add, show B [b] = [some b] from rfl, List.singleton_append]
      using chain hs (ih (some b::l))

def prefixWord (p : Word) := field p.length ++ p
def stage (p r : Word) : Config :=
  R 5 (none :: B (prefixWord p).reverse) (B r)

theorem begin_run (x : Word) : run (R 0 [] (B x)) (stage [] x) 5 := by
  have h0 : run (R 0 [] (B x)) (L 1 [] (B x)) 1 := moveL _ _ rfl
  have h1 : run (L 1 [] (B x)) (R 5 [none, some false] (B x)) 4 := rfl
  exact chain h0 h1

theorem grow_left (u : Word) (b : Bool) (tail : Strip) :
    run (R 5 (none :: B u.reverse) (some b :: tail))
      (R 5 (none :: B (true :: (u ++ [b])).reverse) tail)
      (2 * u.length + 8) := by
  have h0 : run (R 5 (none :: B u.reverse) (some b :: tail))
      (L 10 (B (u ++ [b]).reverse) (none::tail)) 3 := by
    rw [List.reverse_append, bytes_append]
    cases b <;> rfl
  have h1 := scanL 10 (u ++ [b]).reverse [] (none::tail)
    (fun _ => rfl)
  rw [List.append_nil, List.reverse_reverse, List.length_reverse] at h1
  have h2 : run (L 10 [] (B (u ++ [b]) ++ none :: tail))
      (R 11 [] (B (true :: (u ++ [b])) ++ none :: tail)) 1 := rfl
  have h3 := scanR 11 (true :: (u ++ [b])) [] (none::tail)
    (fun _ => rfl)
  rw [List.append_nil] at h3
  have h4 : run (R 11 (B (true :: (u ++ [b])).reverse) (none::tail))
      (R 5 (none :: B (true :: (u ++ [b])).reverse) tail) 1 := rfl
  rw [show 2*u.length+8 = 3+(u++[b]).reverse.length+1+(true::(u++[b])).length+1 by
    simp only [List.length_reverse, List.length_append, List.length_cons, List.length_nil]; omega,
    List.length_reverse]
  exact chain (chain (chain (chain h0 h1) h2) h3) h4

theorem prefix_snoc (p : Word) (b : Bool) :
    prefixWord (p ++ [b]) = true :: (prefixWord p ++ [b]) := by
  simp only [prefixWord, field, List.length_append, List.length_cons, List.length_nil,
    List.replicate_succ, List.cons_append, List.append_assoc]

theorem prefix_len (p : Word) : (prefixWord p).length = 2*p.length + 1 := by
  simp only [prefixWord, field, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

theorem rounds (p r : Word) :
    run (stage p r) (stage (p ++ r) [])
      (4*p.length*r.length + 2*r.length^2 + 8*r.length) := by
  induction r generalizing p with
  | nil => rw [List.append_nil]; rfl
  | cons b r ih =>
    have f := grow_left (prefixWord p) b (B r)
    rw [← prefix_snoc, prefix_len] at f
    have h := chain f (ih (p++[b]))
    rw [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at h
    rw [List.length_cons, show 4*p.length*(r.length+1) + 2*(r.length+1)^2 + 8*(r.length+1) =
      2*(2*p.length+1)+8 + (4*(p.length+1)*r.length + 2*r.length^2 + 8*r.length) by ring]
    exact h

theorem rewind (u : Word) :
    run (R 5 (none :: B u.reverse) []) (R 14 [] (B u)) (u.length+3) := by
  have h0 : run (R 5 (none :: B u.reverse) []) (L 12 (none :: B u.reverse) []) 1 :=
    moveL _ _ rfl
  have h1 : run (L 12 (none :: B u.reverse) []) (L 13 (B u.reverse) [none]) 1 := rfl
  have h2 := scanL 13 u.reverse [] [none] (fun _ => rfl)
  rw [List.append_nil, List.reverse_reverse, List.length_reverse] at h2
  have h3 : run (L 13 [] (B u ++ [none])) (R 14 [] (B u ++ [none])) 1 := moveR _ _ rfl
  rw [← trim 14 [] (B u) 1, show u.length+3 = 1+1+u.length+1 by omega]
  exact chain (chain (chain h0 h1) h2) h3

theorem clean (x : Word) : CleanBind.Clean M x (field x.length ++ x) (9*(x.length+1)^2) := by
  have h := rounds [] x
  rw [List.nil_append, List.length_nil] at h
  have g := chain (chain (begin_run x) h) (rewind (prefixWord x))
  refine ⟨_,_,?_,g,rfl,rfl⟩
  rw [prefix_len]
  nlinarith [Nat.zero_le x.length]

theorem mark {ι : Type} (x : ι → Word) :
    CleanBind.PolyClean x (fun i => field (x i).length ++ x i) :=
  ⟨14,M,9,2,fun i => clean (x i)⟩

end Gap.Head




namespace Gap.Wires
open PEqualBQP PEqualBQP.UniformLanguages CleanBind CleanLoop

variable {w : ℕ}

def bits (s : Bits w) : Word := List.ofFn (fun i => decide (s i = 1))

@[simp] theorem length (s : Bits w) : (bits s).length = w := List.length_ofFn

theorem bits_length (s : Bits w) : (bits s).length = w := length s

theorem get (s : Bits w) (i : Fin w) :
    (bits s)[i.val]?.getD false = decide (s i = 1) := by
  rw [List.getElem?_eq_getElem (show i.val < (bits s).length by rw [length]; exact i.isLt)]
  simp only [bits,List.getElem_ofFn,Option.getD_some]

theorem bits_initial (x : Word) (a : ℕ) :
    bits (initial x a) = x ++ List.replicate a false := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [bits,List.getElem_ofFn]
  by_cases h : i < x.length
  · rw [List.getElem_append_left h]
    simp [initial,h]
  · rw [List.getElem_append_right (Nat.le_of_not_gt h),List.getElem_replicate]
    simp [initial,h]

theorem bits_write (s : Bits w) (g : Nand w) :
    bits (g.write s) = (bits s).set g.dst.val
      (!(((bits s)[g.a.val]?.getD false) && ((bits s)[g.b.val]?.getD false))) := by
  rw [get,get]
  apply List.ext_getElem (by simp)
  intro j hj hk
  rw [List.getElem_set]
  by_cases h : g.dst.val = j
  · subst j
    simp only [bits,List.getElem_ofFn,Nand.write,Fin.eta,Function.update_self,ite_true,Nand.value]
    exact (by decide : ∀ a b : Fin 2,
      decide (1 - a*b = 1) = !(decide (a = 1) && decide (b = 1))) _ _
  · simp only [ite_eq_right h,bits,List.getElem_ofFn,Nand.write]
    exact congrArg (fun a : Fin 2 => decide (a = 1))
      (Function.update_of_ne (fun e => h (congrArg Fin.val e.symm)) (g.value s) s)

def tape (out : Fin w) (gs : List (Nand w)) (s : Bits w) : Word :=
  field gs.length ++ (field w ++ (field out.val ++ (gs.flatMap Nand.code ++ bits s)))

private theorem remaining (gs : List (Nand w)) (t : ℕ) :
    ((gs.drop t).flatMap Nand.code).length ≤ (gs.flatMap Nand.code).length := by
  have e := congrArg (fun l : List (Nand w) => (l.flatMap Nand.code).length)
    (List.take_append_drop t gs)
  simp only [List.flatMap_append,List.length_append] at e
  omega

/-- A single machine for one gate, independent of width and program length,
suffices for the entire left fold. The tape never grows between iterations. -/
theorem iterate {ι : Type} (w : ι → ℕ) (out : ∀ i, Fin (w i))
    (gs : ∀ i, List (Nand (w i))) (s : ∀ i, Bits (w i))
    (step : ∀ {J : Type} (v : J → ℕ) (o : ∀ j, Fin (v j)) (g : ∀ j, Nand (v j))
      (r : ∀ j, List (Nand (v j))) (b : ∀ j, Bits (v j)),
      PolyClean (fun j => tape (o j) (g j :: r j) (b j))
        (fun j => tape (o j) (r j) ((g j).write (b j)))) :
    PolyClean (fun i => tape (out i) (gs i) (s i))
      (fun i => tape (out i) [] (runNand (gs i) (s i))) := by
  let k := fun i => (gs i).length
  let x := fun i t => tape (out i) ((gs i).drop t) (runNand ((gs i).take t) (s i))
  suffices h : PolyClean (fun i => x i 0) (fun i => x i (k i)) by
    simpa only [x,k,List.drop_zero,List.take_zero,List.drop_length,List.take_length,
      runNand,List.foldl_nil] using h
  apply poly_of_bounded_words x k
  · intro i j hj
    have he : ((gs i).drop j).length = (k i - (j+1)) + 1 := by
      rw [List.length_drop]
      change k i - j = _
      omega
    simp only [x,tape,field,he,List.replicate_succ]
    rfl
  · intro i
    simp [x,k,tape,field]
  · refine ⟨1,1,fun i => ?_⟩
    simp only [x,k,tape,List.drop_zero,List.length_append,CounterLang.markLen,one_mul,pow_one]
    omega
  · refine ⟨1,1,fun i j _ => ?_⟩
    have h := remaining (gs i) j
    simp only [x,tape,List.drop_zero,List.length_append,CounterLang.markLen,one_mul,pow_one,
      List.length_drop,length]
    omega
  · let v := fun e : Edge k => w e.val.1
    let o := fun e : Edge k => out e.val.1
    let g := fun e : Edge k => (gs e.val.1)[e.val.2]'e.property
    let r := fun e : Edge k => (gs e.val.1).drop (e.val.2+1)
    let b := fun e : Edge k => runNand ((gs e.val.1).take e.val.2) (s e.val.1)
    have h₀ (e : Edge k) : x e.val.1 e.val.2 = tape (o e) (g e :: r e) (b e) := by
      unfold x
      rw [List.drop_eq_getElem_cons (show e.val.2 < (gs e.val.1).length from e.property)]
    have h₁ (e : Edge k) : x e.val.1 (e.val.2+1) =
        tape (o e) (r e) ((g e).write (b e)) := by
      unfold x
      rw [List.take_succ_eq_append_getElem (show e.val.2 < (gs e.val.1).length from e.property),
        runNand,List.foldl_append]
      rfl
    simp only [h₁,h₀]
    exact step v o g r b

end Gap.Wires








namespace Gap.Access
open PEqualBQP.UniformLanguages CleanBind CounterLang
variable {ι : Type}

private def span : ℕ → Env → ℕ
  | 0, _ => 0
  | d+1, v => CounterLang.read 0 v + 1 + span d v.tail

private theorem span_num (d : ℕ) : Num (span d) := by
  induction d with
  | zero => exact Num.const 0
  | succ d ih => exact ((Num.var 0).add (.const 1)).add ih.lift

private theorem span_length (l : Env) : span l.length l = (l.flatMap field).length := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp only [List.length_cons,span,List.tail_cons,List.flatMap_cons,List.length_append,
      markLen,ih]
    rfl

private def keep (d : ℕ) := (List.range d).map (fun j => CounterLang.read (j+1))

private theorem keep_tail (l : Env) (n : ℕ) :
    (keep l.length).map (fun f => f (n::l)) = l := by
  apply List.ext_getElem
  · simp [keep]
  · intro k hk hk'
    simp only [keep,List.getElem_map,List.getElem_range]
    change (l[k]?).getD 0 = _
    rw [List.getElem?_eq_getElem hk']
    rfl

private theorem rotate (d : ℕ) (l : ι → Env) (hl : ∀ i, (l i).length = d)
    (u v : ι → Word) :
    PolyClean (fun i => field (u i).length ++ enc (l i) (u i ++ v i))
      (fun i => enc (l i) (v i ++ u i)) := by
  have single (w : Word) : w.flatMap (fun b => [b]) = w := by
    induction w <;> simp_all
  simpa only [single,enc] using walk d l hl u v (fun b => [b])

-- Subtract the register block and suffix lengths from the full tape length.
-- This gives exactly the number of leading data bits to rotate out of the way.
private theorem seek (d : ℕ) (l : ι → Env) (hl : ∀ i, (l i).length = d)
    (u v : ι → Word) :
    PolyClean (fun i => field (v i).length ++ enc (l i) (u i ++ v i))
      (fun i => field (v i).length ++ enc (l i) (v i ++ u i)) := by
  let r := fun i => (v i).length :: l i
  have hr (i : ι) : (r i).length = d+1 := by simp [r,hl]
  let w := fun i => u i ++ v i
  let x := fun i => enc (r i) (w i)
  let z := fun i => (x i).length :: r i
  let f := fun p : Env => CounterLang.read 0 p - span (d+1) p.tail - CounterLang.read 1 p
  have hf : Num f := ((Num.var 0).sub (span_num (d+1)).lift).sub (.var 1)
  have hf' (i : ι) : f (z i) = (u i).length := by
    change (x i).length - span (d+1) (r i) - (v i).length = _
    rw [← hr i,span_length]
    simp only [x,enc,w,List.length_append]
    omega
  have hk (i : ι) : (keep (d+1)).map (fun g => g (z i)) = r i := by
    rw [← hr i]
    exact keep_tail _ _
  have transform := regs (d+2) z (fun i => by simp [z,hr]) w (f :: keep (d+1)) (by
    intro g hg
    rcases List.mem_cons.mp hg with h | h
    · exact h.symm ▸ hf
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact Num.var _)
  simp only [List.map_cons,hf',hk,enc,List.flatMap_cons,List.append_assoc] at transform
  have a : PolyClean x (fun i => field (u i).length ++ x i) := by
    refine compose_clean (Head.mark x) ?_
    simpa only [z,x,enc,List.flatMap_cons,List.append_assoc] using transform
  simpa only [x,w,r,enc,List.flatMap_cons,List.append_assoc] using
    compose_clean a (rotate (d+1) r hr u v)

private theorem save (b : ι → Bool) (x y : ι → Word) (h : PolyClean x y) :
    PolyClean (fun i => b i :: x i) (fun i => field (b i).toNat ++ y i) := by
  obtain ⟨s,M,c,k,run⟩ := h
  have branch {J : Type} (j : J → ι) (a : Bool) (ha : ∀ i, b (j i) = a) :
      PolyClean (fun i => b (j i) :: x (j i)) (fun i => field (b (j i)).toNat ++ y (j i)) := by
    simp only [ha]
    exact compose_clean (CleanBranch.remove_flag (fun _ => a) (fun i => x (j i)))
      (compose_clean ⟨s,M,c,k,fun i => run (j i)⟩ (pushConst a.toNat (fun i => y (j i))))
  refine CleanBranch.by_head _ _ ?_ ?_
  · exact branch Subtype.val true (fun i => Option.some.inj i.property)
  · exact branch Subtype.val false (fun i => Bool.eq_false_iff.mpr fun e =>
      i.property (congrArg some e))

theorem fetch (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d)
    (u v : ι → Word) (b : ι → Bool) :
    PolyClean (fun i => field ((v i).length+1) ++ enc (l i) (u i ++ b i :: v i))
      (fun i => field (b i).toNat ++ enc (l i) (u i ++ b i :: v i)) := by
  let t := fun i => b i :: v i
  let r := fun i => (t i).length :: l i
  have hr (i : ι) : (r i).length = d+1 := by simp [r,hl]
  have peek := CleanBranch.peek (d+1) r (fun i => t i ++ u i) hr
  simp only [r,List.flatMap_cons,List.append_assoc] at peek
  exact compose_clean (seek d l hl u t)
    (compose_clean peek (save b _ _ (rotate d l hl t u)))

theorem store (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d)
    (u v : ι → Word) (b : ι → Bool) (c : Bool) :
    PolyClean (fun i => field ((v i).length+1) ++ enc (l i) (u i ++ b i :: v i))
      (fun i => enc (l i) (u i ++ c :: v i)) := by
  let r := fun i => ((v i).length+1) :: l i
  have hr (i : ι) : (r i).length = d+1 := by simp [r,hl]
  let rest := fun i => v i ++ u i
  have replace := compose_clean (Register.delete_after (d+1) r hr b rest)
    (Register.insert_after (d+1) r hr c rest)
  simp only [r,List.flatMap_cons,List.append_assoc] at replace
  exact compose_clean (seek d l hl u (fun i => b i :: v i))
    (compose_clean replace (rotate d l hl (fun i => c :: v i) u))

end Gap.Access






namespace Gap.BitIO
open PEqualBQP PEqualBQP.UniformLanguages CleanBind CounterLang
variable {ι : Type} {n : ℕ}

private def left (u : Word) (s : Bits n) (a : Fin n) := u ++ (Wires.bits s).take a.val
private def right (s : Bits n) (a : Fin n) := (Wires.bits s).drop (a.val+1)
private def bit (s : Bits n) (a : Fin n) := (Wires.bits s)[a.val]?.getD false

private theorem distance (s : Bits n) (a : Fin n) :
    (right s a).length + 1 = n - a.val := by
  rw [right,List.length_drop,Wires.length]
  omega

private theorem split_bit (u : Word) (s : Bits n) (a : Fin n) :
    left u s a ++ bit s a :: right s a = u ++ Wires.bits s := by
  have h : a.val < (Wires.bits s).length := by rw [Wires.length]; exact a.isLt
  rw [left,bit,right,List.append_assoc,List.getElem?_eq_getElem h,Option.getD_some,
    ← List.drop_eq_getElem_cons h,List.take_append_drop]

private theorem set_bit (u : Word) (s : Bits n) (a : Fin n) (c : Bool) :
    left u s a ++ c :: right s a = u ++ (Wires.bits s).set a.val c := by
  have h : a.val < (Wires.bits s).length := by rw [Wires.length]; exact a.isLt
  rw [left,right,List.append_assoc,List.set_eq_take_append_cons_drop,ite_eq_left h]

theorem fetch (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d)
    (w : ι → ℕ) (s : ∀ i, Bits (w i)) (a : ∀ i, Fin (w i)) (u : ι → Word) :
    PolyClean (fun i => field (w i - (a i).val) ++ enc (l i) (u i ++ Wires.bits (s i)))
      (fun i => field ((Wires.bits (s i))[(a i).val]?.getD false).toNat ++
        enc (l i) (u i ++ Wires.bits (s i))) := by
  have h := Access.fetch d l hl (fun i => left (u i) (s i) (a i))
    (fun i => right (s i) (a i)) (fun i => bit (s i) (a i))
  simp only [distance,split_bit] at h
  exact h

theorem store (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d)
    (w : ι → ℕ) (s : ∀ i, Bits (w i)) (a : ∀ i, Fin (w i)) (u : ι → Word) (c : Bool) :
    PolyClean (fun i => field (w i - (a i).val) ++ enc (l i) (u i ++ Wires.bits (s i)))
      (fun i => enc (l i) (u i ++ (Wires.bits (s i)).set (a i).val c)) := by
  have h := Access.store d l hl
    (fun i => left (u i) (s i) (a i)) (fun i => right (s i) (a i))
    (fun i => bit (s i) (a i)) c
  simp only [distance,split_bit] at h
  simpa only [set_bit] using h

theorem put (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d)
    (w : ι → ℕ) (s : ∀ i, Bits (w i)) (a : ∀ i, Fin (w i)) (u : ι → Word) (c : ι → Bool) :
    PolyClean (fun i => field (c i).toNat ++
        (field (w i - (a i).val) ++ enc (l i) (u i ++ Wires.bits (s i))))
      (fun i => enc (l i) (u i ++ (Wires.bits (s i)).set (a i).val (c i))) := by
  let x := fun i => field (w i - (a i).val) ++ enc (l i) (u i ++ Wires.bits (s i))
  have branch {J : Type} (j : J → ι) (b : Bool) (h : ∀ i, c (j i) = b) :
      PolyClean (fun i => field (c (j i)).toNat ++ x (j i))
        (fun i => enc (l (j i)) (u (j i) ++ (Wires.bits (s (j i))).set (a (j i)).val (c (j i)))) := by
    simp only [h]
    exact compose_clean (wipe (fun _ => b.toNat) (fun i => x (j i)))
      (store d (l ∘ j) (fun i => hl (j i)) (w ∘ j) (fun i => s (j i))
        (fun i => a (j i)) (u ∘ j) b)
  have flag (i : ι) : (field (c i).toNat ++ x i).head? = some true ↔ c i = true := by
    rw [fieldHead]
    cases c i <;> decide
  refine CleanBranch.by_head (fun i => field (c i).toNat ++ x i) _ ?_ ?_
  · exact branch Subtype.val true (fun i => (flag i.val).mp i.property)
  · exact branch Subtype.val false (fun i => Bool.eq_false_iff.mpr (mt (flag i.val).mpr i.property))

end Gap.BitIO








namespace Gap.Wires
open PEqualBQP PEqualBQP.UniformLanguages CleanBind CleanLoop CounterLang

variable {ι : Type}

/-- Keep the length register while moving its payload to the end. -/
theorem moveInput (x w : ι → Word) :
    PolyClean (fun i => field (x i).length ++ x i ++ w i)
      (fun i => field (x i).length ++ (w i ++ x i)) := by
  have h := Register.copy 0 (fun _ => []) (fun _ => rfl)
    (fun i => (x i).length) (fun i => x i ++ w i)
  have g := Gap.walk 1 (fun i => [(x i).length]) (fun _ => rfl) x w (fun b => [b])
  simp only [List.flatMap_nil,List.nil_append,List.flatMap_singleton,List.flatMap_singleton'] at h g
  simpa only [List.append_assoc] using compose_clean h g

/-- Convert the unary count into that many zero-valued work wires. -/
theorem zeros (a : ι → ℕ) (w : ι → Word) :
    PolyClean (fun i => field (a i) ++ w i) (fun i => w i ++ List.replicate (a i) false) := by
  let z := fun i t => w i ++ List.replicate t false
  suffices h : PolyClean (fun i => field (a i) ++ z i 0) (fun i => z i (a i)) by
    simpa only [z,List.replicate_zero,List.append_nil] using h
  apply countdown a z
  · refine ⟨1,1,fun i j hj => ?_⟩
    simp only [z,List.length_append,List.length_replicate,one_mul,pow_one]
    omega
  · simpa only [z,List.nil_append,List.replicate_succ',List.append_assoc] using
      ComposedGenerators.clean_wrap
        (fun e : Edge a => field (a e.val.1 - e.val.2) ++ z e.val.1 e.val.2) [] [false]

theorem setup (x : ι → Word) (C : ∀ i, Program Nand (x i).length) :
    PolyClean (fun i => field (x i).length ++ x i ++ (C i).code Nand.code)
      (fun i => tape (C i).output (C i).gates (initial (x i) (C i).ancillas)) := by
  let a := fun i => (C i).ancillas
  let o := fun i => (C i).output.val
  let k := fun i => (C i).gates.length
  let n := fun i => (x i).length
  let w := fun i => (C i).gates.flatMap Nand.code ++ x i
  have h := Gap.regs 4 (fun i => [n i,a i,o i,k i]) (fun _ => rfl) w
    [read 1,read 3,fun v => read 0 v + read 1 v,read 2] (by
      intro f hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact .var 1
      · exact .var 3
      · exact (Num.var 0).add (.var 1)
      · exact .var 2)
  have h' : PolyClean (fun i => field (n i) ++ ((C i).code Nand.code ++ x i))
      (fun i => field (a i) ++ (field (k i) ++
        (field (n i + a i) ++ (field (o i) ++ w i)))) := by
    simpa [enc,Program.code,List.append_assoc,CounterLang.read,a,o,k,n,w] using h
  have g := zeros a (fun i => field (k i) ++ (field (n i + a i) ++ (field (o i) ++ w i)))
  simpa only [tape,bits_initial,List.append_assoc,a,o,k,n,w] using
    compose_clean (moveInput x (fun i => (C i).code Nand.code)) (compose_clean h' g)

end Gap.Wires






namespace Gap.Wires
open PEqualBQP PEqualBQP.UniformLanguages CleanBind CounterLang
variable {ι : Type}

theorem select_bit (x y : ι → Word) (b : ι → Bool) :
    PolyClean (fun i => field (x i).length ++ (field (y i).length ++ (x i ++ b i :: y i)))
      (fun i => [b i]) := by
  have empty (u : Word) : u.flatMap (fun _ => ([] : Word)) = [] := by
    induction u with
    | nil => rfl
    | cons _ _ ih => exact ih
  let l (i : ι) := [(y i).length]
  have h₀ := walk 1 l (fun _ => rfl) x (fun i => b i :: y i) (fun _ => [])
  have h₁ := walk_step 1 l (fun _ => rfl) b y (fun z => [z])
  have h₂ := walk 0 (fun _ => []) (fun _ => rfl) y (fun i => [b i]) (fun _ => [])
  simp only [l,empty,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append] at h₀ h₁ h₂
  exact compose_clean (compose_clean h₀ h₁) h₂

theorem readout (w : ι → ℕ) (out : ∀ i, Fin (w i)) (s : ∀ i, Bits (w i)) :
    PolyClean (fun i => tape (out i) [] (s i)) (fun i => [decide (s i (out i) = 1)]) := by
  let x (i : ι) := (bits (s i)).take (out i).val
  let y (i : ι) := (bits (s i)).drop ((out i).val + 1)
  let b (i : ι) := decide (s i (out i) = 1)
  have ht (i : ι) : (out i).val < (bits (s i)).length := by rw [length]; exact (out i).isLt
  have hx (i : ι) : (x i).length = (out i).val := by
    unfold x
    rw [List.length_take,min_eq_left (ht i).le]
  have hy (i : ι) : (y i).length = w i - (out i).val - 1 := by
    simp only [y,List.length_drop,length,Nat.sub_sub]
  have hs (i : ι) : x i ++ b i :: y i = bits (s i) := by
    have hb := get (s i) (out i)
    rw [List.getElem?_eq_getElem (ht i),Option.getD_some] at hb
    have h := List.take_append_drop (out i).val (bits (s i))
    rw [List.drop_eq_getElem_cons (ht i),hb] at h
    exact h
  have setup : PolyClean (fun i => tape (out i) [] (s i))
      (fun i => field (out i).val ++ (field (w i - (out i).val - 1) ++ bits (s i))) := by
    have h := regs 3 (fun i => [0,w i,(out i).val]) (fun _ => rfl) (fun i => bits (s i))
      [read 2,fun v => read 1 v - read 2 v - 1] (by
        intro f hf
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl | rfl
        · exact .var 2
        · exact ((Num.var 1).sub (.var 2)).sub (.const 1))
    simpa only [tape,enc,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
      List.length_nil,List.append_nil,List.nil_append,List.append_assoc] using! h
  have pick := select_bit x y b
  simp only [hx,hy,hs] at pick
  exact compose_clean setup pick

end Gap.Wires




namespace Gap.Wires
open PEqualBQP PEqualBQP.UniformLanguages CleanBind CounterLang

private theorem nandNat (a b : Bool) : 1 - b.toNat*a.toNat = (!(a && b)).toNat := by
  cases a <;> cases b <;> rfl

theorem step {ι : Type} (w : ι → ℕ) (o : ∀ i, Fin (w i)) (g : ∀ i, Nand (w i))
    (r : ∀ i, List (Nand (w i))) (s : ∀ i, Bits (w i)) :
    PolyClean (fun i => tape (o i) (g i :: r i) (s i))
      (fun i => tape (o i) (r i) ((g i).write (s i))) := by
  let a := fun i => (g i).a
  let b := fun i => (g i).b
  let d := fun i => (g i).dst
  let u := fun i => (r i).flatMap Nand.code
  let v := fun i => u i ++ bits (s i)
  let k := fun i => (r i).length
  let x := fun i => (bits (s i))[(a i).val]?.getD false
  let y := fun i => (bits (s i))[(b i).val]?.getD false
  let e := fun i => w i - (d i).val
  let t := fun i => w i - (b i).val
  let z := fun i => [k i,w i,(o i).val]
  let l := fun i => [k i+1,w i,(o i).val,0,(a i).val,(b i).val,(d i).val]
  have init := regs 7 l (fun _ => rfl) v
    [fun j => read 1 j-read 4 j,fun j => read 1 j-read 5 j,
     fun j => read 1 j-read 6 j,fun j => read 0 j-1,read 1,read 2] (by
      simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
      exact ⟨.sub (.var 1) (.var 4),.sub (.var 1) (.var 5),.sub (.var 1) (.var 6),
        .sub (.var 0) (.const 1),.var 1,.var 2⟩)
  have first := BitIO.fetch 5 (fun i => t i :: e i :: z i) (fun _ => rfl) w s a u
  have sw := regs 6 (fun i => (x i).toNat :: t i :: e i :: z i) (fun _ => rfl) v
    [read 1,read 0,read 2,read 3,read 4,read 5] (by
      simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
      exact ⟨.var 1,.var 0,.var 2,.var 3,.var 4,.var 5⟩)
  have second := BitIO.fetch 5 (fun i => (x i).toNat :: e i :: z i) (fun _ => rfl) w s b u
  have gate := regs 6 (fun i => (y i).toNat :: (x i).toNat :: e i :: z i)
    (fun _ => rfl) v [fun j => 1-read 0 j*read 1 j,read 2,read 3,read 4,read 5] (by
      simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
      exact ⟨.sub (.const 1) (.mul (.var 0) (.var 1)),.var 2,.var 3,.var 4,.var 5⟩)
  change PolyClean _ (fun i => enc ((1-(y i).toNat*(x i).toNat)::e i::z i) (v i)) at gate
  simp only [nandNat] at gate
  have put := BitIO.put 3 z (fun _ => rfl) w s d u (fun i => !(x i && y i))
  change PolyClean _ (fun i => enc ((w i - (a i).val) :: t i :: e i :: z i) (v i)) at init
  change PolyClean _ (fun i => enc (t i :: (x i).toNat :: e i :: z i) (v i)) at sw
  simp only [enc,List.flatMap_cons,List.append_assoc] at init first sw second gate put
  have run := compose_clean (compose_clean (compose_clean (compose_clean
    (compose_clean init first) sw) second) gate) put
  simp only [tape,Nand.code,List.flatMap_cons,List.length_cons,bits_write,List.append_assoc]
  simpa only [l,enc,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,z]
    using run
end Gap.Wires





namespace Gap.Wires
open PEqualBQP PEqualBQP.UniformLanguages CleanBind

theorem eval {ι : Type} (x : ι → Word) (C : ∀ i, Program Nand (x i).length) :
    PolyTransduces (fun i => field (x i).length ++ x i ++ (C i).code Nand.code)
      (fun i => [decide (runNand (C i).gates (initial (x i) (C i).ancillas) (C i).output = 1)]) := by
  let w := fun i => (x i).length + (C i).ancillas
  let out := fun i => (C i).output
  let g := fun i => (C i).gates
  let s := fun i => initial (x i) (C i).ancillas
  have loop := iterate w out g s step
  have last := readout w out (fun i => runNand (g i) (s i))
  obtain ⟨n,M,a,p,run⟩ := compose_clean (setup x C) (compose_clean loop last)
  exact ⟨n,M,a,p,fun i => forget (run i)⟩
end Gap.Wires



end PEqualBQP.Outside.L_child_d169de5ffc5ef504574ee614aaab1bf448ecb5b3360d5bdb46a0acc362d9bf23

open PEqualBQP.Outside.L_child_d169de5ffc5ef504574ee614aaab1bf448ecb5b3360d5bdb46a0acc362d9bf23

theorem PEqualBQP.Outside.L_child_d169de5ffc5ef504574ee614aaab1bf448ecb5b3360d5bdb46a0acc362d9bf23 :
    ∀ (x1 : Type) (x2 : x1 → PEqualBQP.UniformLanguages.Word) (x3 : (x3 : x1) → PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.Nand (List.length (x2 x3))), PEqualBQP.UniformLanguages.PolyTransduces (fun (x4 : x1) => PEqualBQP.UniformLanguages.field (List.length (x2 x4)) ++ x2 x4 ++ (x3 x4).code fun {x5 : ℕ} => PEqualBQP.UniformLanguages.Nand.code) fun (x4 : x1) => [Decidable.decide (PEqualBQP.UniformLanguages.runNand (x3 x4).gates (PEqualBQP.UniformLanguages.initial (x2 x4) (x3 x4).ancillas) (x3 x4).output = (1 : Fin (2 : ℕ)))] := by
  intro ι x C
  exact Gap.Wires.eval x C
