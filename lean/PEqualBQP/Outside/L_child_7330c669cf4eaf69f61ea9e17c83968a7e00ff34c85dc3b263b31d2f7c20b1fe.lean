import PEqualBQP.Defs

open PEqualBQP.UniformLanguages Turing

namespace PEqualBQP.Outside.L_child_7330c669cf4eaf69f61ea9e17c83968a7e00ff34c85dc3b263b31d2f7c20b1fe

abbrev State := Fin 34
abbrev Config := TM0.Cfg (Option Bool) State
abbrev Strip := List (Option Bool)

def tag (b : Bool) (q₀ q₁ : State) : State := if b then q₁ else q₀

-- At state 5 the tape contains field p.length, p, a blank, the unread
-- suffix, another blank and p. The head reads the suffix's first symbol.
def M : Machine 33 := fun q a =>
  match q.val with
  | 0 => some (1, .move .left)
  | 1 => some (2, .move .left)
  | 2 => some (3, .write (some false))
  | 3 => some (4, .move .right)
  | 4 => some (5, .move .right)
  | 5 =>
    match a with
    | none => some (20, .move .right)
    | some b => some (tag b 6 7, .write none)
  | 6 => some (8, .move .left)
  | 7 => some (9, .move .left)
  | 8 => some (10, .write (some false))
  | 9 => some (11, .write (some true))
  | 10 => if a.isSome then some (10, .move .left) else some (12, .write (some true))
  | 11 => if a.isSome then some (11, .move .left) else some (13, .write (some true))
  | 12 => if a.isSome then some (12, .move .right) else some (14, .move .right)
  | 13 => if a.isSome then some (13, .move .right) else some (15, .move .right)
  | 14 => if a.isSome then some (14, .move .right) else some (16, .move .right)
  | 15 => if a.isSome then some (15, .move .right) else some (17, .move .right)
  | 16 => if a.isSome then some (16, .move .right) else some (18, .write (some false))
  | 17 => if a.isSome then some (17, .move .right) else some (18, .write (some true))
  | 18 => if a.isSome then some (18, .move .left) else some (19, .move .left)
  | 19 => if a.isSome then some (19, .move .left) else some (5, .move .right)
  -- Shift the second copy two places left to close the two gaps.
  | 20 =>
    match a with
    | none => some (30, .move .left)
    | some b => some (tag b 21 22, .write none)
  | 21 => some (23, .move .left)
  | 22 => some (24, .move .left)
  | 23 => some (25, .move .left)
  | 24 => some (26, .move .left)
  | 25 => some (27, .write (some false))
  | 26 => some (27, .write (some true))
  | 27 => some (28, .move .right)
  | 28 => some (29, .move .right)
  | 29 => some (20, .move .right)
  | 30 => some (31, .move .left)
  | 31 => some (32, .move .left)
  | 32 => if a.isSome then some (32, .move .left) else some (33, .move .right)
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
abbrev tick (z : Option Config) := z.bind (TM0.step M)
def run (x y : Config) (k : ℕ) := tick^[k] (some x) = some y

theorem trim (q : State) (l r : Strip) (n : ℕ) :
    R q l (r ++ List.replicate n none) = R q l r := by
  have h : ListBlank.mk r = ListBlank.mk (r ++ List.replicate n none) :=
    Quotient.sound (show BlankRel r (r ++ List.replicate n none) from Or.inl ⟨n,rfl⟩)
  unfold R right Tape.mk₂
  rw [← h]

theorem chain {x y z : Config} {i j : ℕ} (f : run x y i) (g : run y z j) :
    run x z (i+j) := by
  unfold run at *
  rw [Nat.add_comm, Function.iterate_add_apply, f, g]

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
  R 5 (none :: B (prefixWord p).reverse) (B r ++ none :: B p)

theorem begin_run (x : Word) : run (R 0 [] (B x)) (stage [] x) 5 := by
  have h0 : run (R 0 [] (B x)) (L 1 [] (B x)) 1 := moveL _ _ rfl
  have h1 : run (L 1 [] (B x)) (R 5 [none, some false] (B x)) 4 := rfl
  change run _ (R 5 [none, some false] (B x ++ List.replicate 1 none)) _
  rw [trim]
  exact chain h0 h1

theorem grow_left (u : Word) (b : Bool) (tail : Strip) :
    run (R 5 (none :: B u.reverse) (some b :: tail))
      (R (tag b 14 15) (none :: B (true :: (u ++ [b])).reverse) tail)
      (2 * u.length + 8) := by
  have h0 : run (R 5 (none :: B u.reverse) (some b :: tail))
      (L (tag b 10 11) (B (u ++ [b]).reverse) (none::tail)) 3 := by
    rw [List.reverse_append, bytes_append]
    cases b <;> rfl
  have h1 := scanL (tag b 10 11) (u ++ [b]).reverse [] (none::tail)
    (fun _ => by cases b <;> rfl)
  rw [List.append_nil, List.reverse_reverse, List.length_reverse] at h1
  have h2 : run (L (tag b 10 11) [] (B (u ++ [b]) ++ none :: tail))
      (R (tag b 12 13) [] (B (true :: (u ++ [b])) ++ none :: tail)) 1 := by
    cases b <;> rfl
  have h3 := scanR (tag b 12 13) (true :: (u ++ [b])) [] (none::tail)
    (fun _ => by cases b <;> rfl)
  rw [List.append_nil] at h3
  have h4 : run (R (tag b 12 13) (B (true :: (u ++ [b])).reverse) (none::tail))
      (R (tag b 14 15) (none :: B (true :: (u ++ [b])).reverse) tail) 1 := by
    cases b <;> rfl
  rw [show 2*u.length+8 = 3+(u++[b]).reverse.length+1+(true::(u++[b])).length+1 by
    simp only [List.length_reverse, List.length_append, List.length_cons, List.length_nil]; omega,
    List.length_reverse]
  exact chain (chain (chain (chain h0 h1) h2) h3) h4

theorem grow_right (p r : Word) (b : Bool) (l : Strip) :
    run (R (tag b 14 15) l (B r ++ none :: B p))
      (L 19 (B r.reverse ++ l) (none :: B (p ++ [b])))
      (r.length + 2*p.length + 4) := by
  have h0 := scanR (tag b 14 15) r l (none :: B p) (fun _ => by cases b <;> rfl)
  have h1 : run (R (tag b 14 15) (B r.reverse ++ l) (none :: B p))
      (R (tag b 16 17) (none :: (B r.reverse ++ l)) (B p)) 1 := by
    cases b <;> rfl
  have h2 := scanR (tag b 16 17) p (none :: (B r.reverse ++ l)) []
    (fun _ => by cases b <;> rfl)
  rw [List.append_nil] at h2
  have h3 : run (R (tag b 16 17) (B p.reverse ++ none :: (B r.reverse ++ l)) [])
      (L 18 (B (p ++ [b]).reverse ++ none :: (B r.reverse ++ l)) []) 1 := by
    rw [List.reverse_append, bytes_append, List.append_assoc]
    cases b <;> rfl
  have h4 := scanL 18 (p ++ [b]).reverse (none :: (B r.reverse ++ l)) [] (fun _ => rfl)
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h4
  have h5 : run (L 18 (none :: (B r.reverse ++ l)) (B (p ++ [b])))
      (L 19 (B r.reverse ++ l) (none :: B (p ++ [b]))) 1 := by
    exact moveL (q := 18) (q' := 19) (B r.reverse ++ l) (none :: B (p ++ [b])) rfl
  rw [show r.length + 2*p.length + 4 =
      r.length + 1 + p.length + 1 + (p ++ [b]).length + 1 by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega]
  exact chain (chain (chain (chain (chain h0 h1) h2) h3) h4) h5

theorem prefix_snoc (p : Word) (b : Bool) :
    prefixWord (p ++ [b]) = true :: (prefixWord p ++ [b]) := by
  simp only [prefixWord, field, List.length_append, List.length_cons, List.length_nil,
    List.replicate_succ, List.cons_append, List.append_assoc]

theorem prefix_len (p : Word) : (prefixWord p).length = 2*p.length + 1 := by
  simp only [prefixWord, field, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

theorem cycle (p r : Word) (b : Bool) :
    run (stage p (b::r)) (stage (p ++ [b]) r)
      (6*p.length + 2*r.length + 15) := by
  let l := none :: B (prefixWord (p ++ [b])).reverse
  have h0 := grow_left (prefixWord p) b (B r ++ none :: B p)
  rw [← prefix_snoc] at h0
  have h1 := grow_right p r b l
  have h2 := scanL 19 r.reverse l (none :: B (p ++ [b])) (fun _ => rfl)
  rw [List.reverse_reverse, List.length_reverse] at h2
  have h3 : run (L 19 l (B r ++ none :: B (p ++ [b]))) (stage (p ++ [b]) r) 1 := rfl
  rw [show 6*p.length + 2*r.length + 15 =
      (2*(prefixWord p).length + 8) + (r.length + 2*p.length + 4) + r.length + 1 by
        rw [prefix_len]; omega]
  exact chain (chain (chain h0 h1) h2) h3

theorem rounds (p r : Word) :
    run (stage p r) (stage (p ++ r) [])
      (6*p.length*r.length + 4*r.length^2 + 11*r.length) := by
  induction r generalizing p with
  | nil => rw [List.append_nil]; rfl
  | cons b r ih =>
    have h := chain (cycle p r b) (ih (p++[b]))
    rw [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at h
    rw [List.length_cons, show 6*p.length*(r.length+1) + 4*(r.length+1)^2 + 11*(r.length+1) =
      6*p.length + 2*r.length + 15 + (6*(p.length+1)*r.length + 4*r.length^2 + 11*r.length) by ring]
    exact h

-- Repeatedly slide the next symbol across the two blank cells.
theorem slide (p : Word) (l : Strip) :
    run (R 20 (none :: none :: l) (B p))
      (R 20 (none :: none :: (B p.reverse ++ l)) []) (7*p.length) := by
  induction p generalizing l with
  | nil => rfl
  | cons b p ih =>
    have hs : run (R 20 (none :: none :: l) (B (b::p)))
        (R 20 (none :: none :: some b :: l) (B p)) 7 := by
      cases b <;> rfl
    rw [List.reverse_cons, bytes_append, List.append_assoc,
        List.length_cons, show 7*(p.length+1) = 7+7*p.length by omega]
    exact chain hs (ih (some b::l))

theorem rewind (u : Word) :
    run (R 20 (none :: none :: B u.reverse) []) (R 33 [] (B u)) (u.length+4) := by
  have h0 : run (R 20 (none :: none :: B u.reverse) [])
      (L 30 (none :: none :: B u.reverse) []) 1 := moveL _ _ rfl
  have h1 : run (L 30 (none :: none :: B u.reverse) [])
      (L 32 (B u.reverse) [none,none]) 2 := rfl
  have h2 := scanL 32 u.reverse [] [none,none] (fun _ => rfl)
  rw [List.append_nil, List.reverse_reverse, List.length_reverse] at h2
  have h3 : run (L 32 [] (B u ++ [none,none])) (R 33 [] (B u ++ [none,none])) 1 :=
    moveR _ _ rfl
  rw [← trim 33 [] (B u) 2, show u.length+4 = 1+2+u.length+1 by omega]
  exact chain (chain (chain h0 h1) h2) h3

theorem finish (p : Word) :
    run (stage p []) (R 33 [] (B (prefixWord p ++ p))) (10*p.length+6) := by
  have h0 : run (stage p []) (R 20 (none :: none :: B (prefixWord p).reverse) (B p)) 1 := rfl
  have h1 := slide p (B (prefixWord p).reverse)
  rw [← bytes_append, ← List.reverse_append] at h1
  rw [show 10*p.length + 6 = 1 + 7*p.length + ((prefixWord p ++ p).length + 4) by
        rw [List.length_append, prefix_len]; omega]
  exact chain (chain h0 h1) (rewind (prefixWord p ++ p))

theorem exact_run (x : Word) :
    run (TM0.init (x.map some)) (R 33 [] (B (field x.length ++ x ++ x)))
      (4*x.length^2 + 21*x.length + 11) := by
  have hr := rounds [] x
  rw [List.nil_append, List.length_nil] at hr
  rw [show 4*x.length^2 + 21*x.length + 11 =
      5 + (6*0*x.length + 4*x.length^2 + 11*x.length) + (10*x.length + 6) by ring]
  exact chain (chain (begin_run x) hr) (finish x)

theorem output (x : Word) :
    OutputsWithin M x (field x.length ++ x ++ x) (11*(x.length+1)^2) := by
  have hb : 4*x.length^2 + 21*x.length + 11 ≤ 11*(x.length+1)^2 := by
    rw [show 11*(x.length+1)^2 =
      (4*x.length^2 + 21*x.length + 11) + (7*x.length^2 + x.length) by ring]
    exact Nat.le_add_right _ _
  refine ⟨R 33 [] (B (field x.length ++ x ++ x)), ⟨⟨⟨_, exact_run x⟩, hb⟩⟩, rfl, ?_⟩
  exact Tape.mk'_right₀ _ _

end PEqualBQP.Outside.L_child_7330c669cf4eaf69f61ea9e17c83968a7e00ff34c85dc3b263b31d2f7c20b1fe

open PEqualBQP.Outside.L_child_7330c669cf4eaf69f61ea9e17c83968a7e00ff34c85dc3b263b31d2f7c20b1fe

theorem PEqualBQP.Outside.L_child_7330c669cf4eaf69f61ea9e17c83968a7e00ff34c85dc3b263b31d2f7c20b1fe :
    PEqualBQP.UniformLanguages.PolyTransduces id fun (x1 : PEqualBQP.UniformLanguages.Word) =>
      PEqualBQP.UniformLanguages.field (List.length x1) ++ x1 ++ x1 := by
  exact ⟨33, M, 11, 2, fun x => output x⟩
