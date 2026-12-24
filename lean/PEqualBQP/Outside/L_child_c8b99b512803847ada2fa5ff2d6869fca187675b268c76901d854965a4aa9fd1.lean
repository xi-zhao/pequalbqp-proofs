import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_child_c8b99b512803847ada2fa5ff2d6869fca187675b268c76901d854965a4aa9fd1

open PEqualBQP.UniformLanguages
open Turing

namespace ClockedHead

abbrev Config (s : ℕ) := TM0.Cfg (Option Bool) (Fin (s + 1))
abbrev Row (s : ℕ) := Fin (s + 1) × (ℤ → Option Bool)

def pad {A : Type} (step : A → Option A) (a : A) : A :=
  (step a).getD a

theorem some_run {A : Type} (step : A → Option A) (a b : A) (n : ℕ)
    (h : (flip bind step)^[n] (some a) = some b) : (pad step)^[n] a = b := by
  induction n generalizing b with
  | zero => exact Option.some.inj h
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases he : (flip bind step)^[n] (some a) with
    | none =>
      rw [he] at h
      change (none : Option A) = some b at h
      cases h
    | some y =>
      rw [he] at h
      change step y = some b at h
      rw [ih y he]
      simp [pad, h]

theorem pad_run {A : Type} (step : A → Option A) (a b : A) (t : ℕ)
    (ht : StateTransition.EvalsToInTime step a (some b) t) (hb : step b = none) :
    (pad step)^[t] a = b := by
  have h := some_run step a b ht.steps ht.evals_in_steps
  have fixed (k : ℕ) : (pad step)^[k] b = b := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [pad, hb]
  rw [← Nat.sub_add_cancel ht.steps_le_m, Function.iterate_add_apply, h, fixed]

variable {s : ℕ}

def start (s : ℕ) (x : Word) : Config s := TM0.init (x.map some)

theorem head_after (M : Machine s) (x : Word) (b : Bool) (t : ℕ)
    (hout : OutputsWithin M x [b] t) :
    ((pad (TM0.step M))^[t] (start s x)).Tape.head = some b := by
  obtain ⟨z, ⟨ht⟩, hb, hz⟩ := hout
  rw [pad_run (TM0.step M) (start s x) z t ht hb]
  have hh := congrArg ListBlank.head hz
  rw [Tape.right₀, ListBlank.head_cons] at hh
  exact hh

-- The control lookup and each cell lookup have finite domains independent of n.
def nextQ (M : Machine s) (q : Fin (s + 1)) (h : Option Bool) : Fin (s + 1) :=
  match M q h with
  | none => q
  | some (q', _) => q'

def cell (M : Machine s) (q : Fin (s + 1)) (h : Option Bool) (center : Bool)
    (left mid right : Option Bool) : Option Bool :=
  match M q h with
  | none => mid
  | some (_, .move .left) => left
  | some (_, .move .right) => right
  | some (_, .write a) => if center then a else mid

theorem stepQ (M : Machine s) (z : Config s) :
    nextQ M z.q z.Tape.head = (pad (TM0.step M) z).q := by
  rcases z with ⟨q, T⟩
  cases h : M q T.head with
  | none => simp [nextQ, pad, TM0.step, h]
  | some p => rcases p with ⟨q', a⟩; simp [nextQ, pad, TM0.step, h]

theorem stepCell (M : Machine s) (z : Config s) (i : ℤ) :
    cell M z.q z.Tape.head (decide (i = 0))
      (z.Tape.nth (i - 1)) (z.Tape.nth i) (z.Tape.nth (i + 1)) =
        (pad (TM0.step M) z).Tape.nth i := by
  rcases z with ⟨q, T⟩
  cases h : M q T.head with
  | none => simp [cell, pad, TM0.step, h]
  | some p =>
    rcases p with ⟨q', a⟩
    cases a with
    | move d => cases d <;> simp [cell, pad, TM0.step, h]
    | write a => simp [cell, pad, TM0.step, h, Tape.write_nth]

def trim (r : ℕ) (f : ℤ → Option Bool) (i : ℤ) : Option Bool :=
  if -(r : ℤ) ≤ i ∧ i ≤ (r : ℤ) then f i else none

def row (r : ℕ) (z : Config s) : Row s := (z.q, trim r z.Tape.nth)

def shrink (M : Machine s) (r : ℕ) (v : Row s) : Row s :=
  (nextQ M v.1 (v.2 0), trim r fun i =>
    cell M v.1 (v.2 0) (decide (i = 0)) (v.2 (i - 1)) (v.2 i) (v.2 (i + 1)))

theorem shrink_row (M : Machine s) (r : ℕ) (z : Config s) :
    shrink M r (row (r + 1) z) = row r (pad (TM0.step M) z) := by
  have center : trim (r+1) z.Tape.nth 0 = z.Tape.head := by
    unfold trim
    have hzero : -((r + 1 : ℕ) : ℤ) ≤ 0 ∧ 0 ≤ ((r + 1 : ℕ) : ℤ) := by omega
    rw [ite_eq_left hzero, Tape.nth_zero]
  apply Prod.ext
  · change nextQ M z.q (trim (r+1) z.Tape.nth 0) = (pad (TM0.step M) z).q
    rw [center, stepQ]
  · funext i
    dsimp only [shrink, row]
    rw [center]
    by_cases hi : -(r : ℤ) ≤ i ∧ i ≤ (r : ℤ)
    · have inside (j : ℤ) (hj : -((r + 1 : ℕ) : ℤ) ≤ j ∧ j ≤ ((r + 1 : ℕ) : ℤ)) :
          trim (r+1) z.Tape.nth j = z.Tape.nth j := ite_eq_left hj
      have opened (f : ℤ → Option Bool) : trim r f i = f i := ite_eq_left hi
      rw [opened, opened, inside (i - 1) (by omega), inside i (by omega), inside (i + 1) (by omega)]
      exact stepCell M z i
    · simp only [trim, ite_eq_right hi]

def run (M : Machine s) : ℕ → Row s → Option Bool
  | 0, v => v.2 0
  | r + 1, v => run M r (shrink M r v)

theorem run_row (M : Machine s) (t : ℕ) (z : Config s) :
    run M t (row t z) = ((pad (TM0.step M))^[t] z).Tape.head := by
  induction t generalizing z with
  | zero => simp [run, row, trim]
  | succ r ih =>
    rw [run, shrink_row, ih, Function.iterate_succ_apply]

def readout (M : Machine s) (t : ℕ) (x : Word) : Option Bool :=
  run M t (row t (start s x))

theorem exact_readout (M : Machine s) (x : Word) (b : Bool) (t : ℕ)
    (h : OutputsWithin M x [b] t) : readout M t x = some b := by
  rw [readout, run_row]
  exact head_after M x b t h

-- Ordinary nonnegative array offsets now replace all relative integers in the simulator.
abbrev Band (s r : ℕ) := Fin (s + 1) × (Fin (2 * r + 1) → Option Bool)

def project (r : ℕ) (v : Row s) : Band s r :=
  (v.1, fun j => v.2 ((j.val : ℤ) - r))

def down (M : Machine s) (r : ℕ) (v : Band s (r+1)) : Band s r :=
  let h := v.2 ⟨r + 1, by omega⟩
  (nextQ M v.1 h, fun j =>
    cell M v.1 h (decide (j.val = r))
      (v.2 ⟨j.val, by omega⟩)
      (v.2 ⟨j.val+1, by omega⟩)
      (v.2 ⟨j.val+2, by omega⟩))

theorem down_project (M : Machine s) (r : ℕ) (v : Row s) :
    down M r (project (r+1) v) = project r (shrink M r v) := by
  apply Prod.ext
  · simp [down, project, shrink]
  · funext j
    dsimp only [down, project, shrink]
    have h : -(r : ℤ) ≤ (j.val : ℤ) - r ∧ (j.val : ℤ) - r ≤ r := by omega
    have hc : decide (j.val = r) = decide ((j.val : ℤ) - r = 0) := by
      by_cases h' : j.val = r
      · simp [h']
      · have hn : (j.val : ℤ) - r ≠ 0 := by omega
        simp [h', hn]
    have hl : (j.val : ℤ) - ↑(r+1 : ℕ) = (j.val : ℤ) - r - 1 := by omega
    have hm : ((j.val+1 : ℕ) : ℤ) - ↑(r+1 : ℕ) = (j.val : ℤ) - r := by omega
    have hr : ((j.val+2 : ℕ) : ℤ) - ↑(r+1 : ℕ) = (j.val : ℤ) - r + 1 := by omega
    simp only [trim, ite_eq_left h, sub_self, hc, hl, hm, hr]

def simulate (M : Machine s) : (t : ℕ) → Band s t → Option Bool
  | 0, v => v.2 0
  | r+1, v => simulate M r (down M r v)

theorem simulate_project (M : Machine s) (r : ℕ) (v : Row s) :
    simulate M r (project r v) = run M r v := by
  induction r generalizing v with
  | zero => simp [simulate, project, run]
  | succ r ih => rw [simulate, down_project, ih, run]

def load (s r : ℕ) (x : Word) : Band s r :=
  (default, fun j => if j.val < r then none else x[j.val - r]?)

theorem init_rel (s : ℕ) (x : Word) (i : ℤ) :
    (start s x).Tape.nth i = if i < 0 then none else x[i.toNat]? := by
  cases i with
  | ofNat n =>
    change (Tape.mk' (ListBlank.mk []) (ListBlank.mk (x.map some))).nth (n : ℤ) = _
    rw [Tape.mk'_nth_nat, ListBlank.nth_mk, List.getI_eq_getElem?_getD, List.getElem?_map]
    rw [ite_eq_right (not_lt.mpr (Int.natCast_nonneg n) : ¬ Int.ofNat n < 0)]
    change (x[n]?.map some).getD default = x[n]?
    cases x[n]? <;> rfl
  | negSucc n =>
    change (ListBlank.mk ([] : List (Option Bool))).nth n = _
    rw [ite_eq_left (by omega : Int.negSucc n < 0), ListBlank.nth_mk, List.getI_nil]
    rfl

theorem load_project (s r : ℕ) (x : Word) :
    load s r x = project r (row r (start s x)) := by
  apply Prod.ext
  · rfl
  · funext j
    dsimp only [load, project, row]
    have h : -(r : ℤ) ≤ (j.val : ℤ) - r ∧ (j.val : ℤ) - r ≤ r := by omega
    unfold trim
    rw [ite_eq_left h, init_rel]
    have ht : ((j.val : ℤ) - r).toNat = j.val - r := by omega
    have hlt : ((j.val : ℤ) - r < 0) ↔ j.val < r := by omega
    simp only [ht, hlt]

theorem simulate_readout (M : Machine s) (r : ℕ) (x : Word) :
    simulate M r (load s r x) = readout M r x := by
  rw [load_project, simulate_project, readout]

theorem simulate_correct (M : Machine s) (x : Word) (b : Bool) (t : ℕ)
    (h : OutputsWithin M x [b] t) : simulate M t (load s t x) = some b := by
  rw [simulate_readout, exact_readout M x b t h]

-- At gate i the only available wires are the n inputs, a constant zero,
-- and the i outputs already written. The destination is implicit in i.
abbrev Wiring (n G : ℕ) :=
  (i : Fin G) → Fin (n + 1 + i.val) × Fin (n + 1 + i.val)

variable {n G : ℕ}

def wireGate (p : Wiring n G) (i : Fin G) : Nand (n + (G + 1)) where
  a := ⟨(p i).1.val, by omega⟩
  b := ⟨(p i).2.val, by omega⟩
  dst := ⟨n + 1 + i.val, by omega⟩
  a_ne := by
    intro e
    have h := congrArg Fin.val e
    change (p i).1.val = n + 1 + i.val at h
    omega
  b_ne := by
    intro e
    have h := congrArg Fin.val e
    change (p i).2.val = n + 1 + i.val at h
    omega

def assemble (p : Wiring n G) : Program Nand n :=
  ⟨G + 1, ⟨n + G, by omega⟩, List.ofFn (wireGate p)⟩

theorem assemble_length (p : Wiring n G) : (assemble p).gates.length = G :=
  List.length_ofFn

theorem assemble_fresh (p : Wiring n G) : Fresh (assemble p) := by
  unfold Fresh
  dsimp only [assemble]
  constructor
  · intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    change n ≤ n + 1 + i.val
    omega
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_ofFn, List.getElem_ofFn]
    intro e
    have h := congrArg Fin.val e
    change n + 1 + i = n + 1 + j at h
    omega

end ClockedHead

open PEqualBQP PEqualBQP.UniformLanguages

namespace ClockedHead

variable {n G : ℕ}

-- A complete proposed assignment must satisfy only one local equation per gate.
def GateEquations (p : Wiring n G) (w : Bits (n + (G + 1))) : Prop :=
  ∀ i : Fin G, w (wireGate p i).dst = (wireGate p i).value w

-- Wires below n are inputs. Wire n is the distinguished zero.
-- Later wires may initially be arbitrary, since each is assigned before use.
theorem prefix_correct (p : Wiring n G) (u w : Bits (n + (G + 1)))
    (hstart : ∀ q : Fin (n + (G + 1)), q.val ≤ n → u q = w q)
    (heq : GateEquations p w) (k : ℕ) (hk : k ≤ G) :
    ∀ q : Fin (n + (G + 1)), q.val < n + 1 + k →
      runNand ((List.ofFn (wireGate p)).take k) u q = w q := by
  induction k with
  | zero =>
    intro q hq
    simpa only [List.take_zero, runNand, List.foldl_nil] using hstart q (by omega)
  | succ k ih =>
    intro q hq
    have hkg : k < G := hk
    have hl : k < (List.ofFn (wireGate p)).length := by
      rw [List.length_ofFn]
      exact hkg
    rw [List.take_succ_eq_append_getElem hl, List.getElem_ofFn]
    let i : Fin G := ⟨k, hkg⟩
    let g := wireGate p i
    let v := runNand ((List.ofFn (wireGate p)).take k) u
    unfold runNand
    rw [List.foldl_append]
    change g.write v q = w q
    by_cases e : q = g.dst
    · subst q
      have ha : v g.a = w g.a := ih (by omega) g.a (p i).1.isLt
      have hb : v g.b = w g.b := ih (by omega) g.b (p i).2.isLt
      have hw : w g.dst = g.value w := heq i
      rw [Nand.write, Function.update_self, hw]
      simp only [Nand.value, ha, hb]
    · rw [Nand.write, Function.update_of_ne e]
      have ne : q.val ≠ n + 1 + k := fun h => e (Fin.ext h)
      exact ih (by omega) q (by omega)

theorem assemble_run (p : Wiring n G) (u w : Bits (n + (G + 1)))
    (hstart : ∀ q : Fin (n + (G + 1)), q.val ≤ n → u q = w q)
    (heq : GateEquations p w) :
    runNand (assemble p).gates u = w := by
  funext q
  have h := prefix_correct p u w hstart heq G (le_refl _) q (by omega)
  rw [List.take_of_length_le (by rw [List.length_ofFn])] at h
  exact h

theorem assemble_run_input (x : Word) (p : Wiring x.length G)
    (w : Bits (x.length + (G + 1)))
    (hin : ∀ j : Fin x.length, w ⟨j.val, by omega⟩ = if x[j.val] then 1 else 0)
    (hz : w ⟨x.length, by omega⟩ = 0)
    (heq : GateEquations p w) :
    runNand (assemble p).gates (initial x (G+1)) = w := by
  refine assemble_run p _ _ ?_ heq
  intro q hq
  rcases lt_or_eq_of_le hq with h | h
  · unfold initial
    rw [dite_eq_left h]
    exact (hin ⟨q.val, h⟩).symm
  · have e : q = ⟨x.length, by omega⟩ := Fin.ext h
    rw [e, hz]
    simp [initial]

end ClockedHead

namespace Lookup
open PEqualBQP PEqualBQP.UniformLanguages

inductive Formula (I : Type) where
  | zero
  | key (i : I)
  | nand (a b : Formula I)

namespace Formula

variable {I : Type}

def eval (x : I → Fin 2) : Formula I → Fin 2
  | .zero => 0
  | .key i => x i
  | .nand a b => 1 - eval x a * eval x b

def inv (a : Formula I) := nand a a
def both (a b : Formula I) := inv (nand a b)
def either (a b : Formula I) := nand (inv a) (inv b)

theorem eval_inv (x : I → Fin 2) (a : Formula I) :
    eval x (inv a) = 1 ↔ eval x a ≠ 1 :=
  (by decide : ∀ c : Fin 2, 1 - c * c = 1 ↔ c ≠ 1) (eval x a)

theorem eval_both (x : I → Fin 2) (a b : Formula I) :
    eval x (both a b) = 1 ↔ eval x a = 1 ∧ eval x b = 1 := by
  rw [both, eval_inv, eval]
  exact (by decide : ∀ c d : Fin 2, 1 - c * d ≠ 1 ↔ c = 1 ∧ d = 1) _ _

theorem eval_either (x : I → Fin 2) (a b : Formula I) :
    eval x (either a b) = 1 ↔ eval x a = 1 ∨ eval x b = 1 := by
  rw [either, eval]
  have h : ∀ c d : Fin 2, 1 - c * d = 1 ↔ c ≠ 1 ∨ d ≠ 1 := by decide
  simp only [h, Ne, eval_inv, not_not]

def literal (a : I → Fin 2) (i : I) : Formula I :=
  if a i = 1 then key i else inv (key i)

def matchRow (a : I → Fin 2) : List I → Formula I
  | [] => inv zero
  | i :: is => both (literal a i) (matchRow a is)

theorem matchRow_correct (a x : I → Fin 2) (is : List I) :
    eval x (matchRow a is) = 1 ↔ ∀ i ∈ is, x i = a i := by
  induction is with
  | nil => simp [matchRow, eval_inv, eval]
  | cons i is ih =>
    have h : eval x (literal a i) = 1 ↔ x i = a i := by
      unfold literal
      split
      · rename_i hi
        simp [eval, hi]
      · rename_i hi
        rw [eval_inv, eval]
        exact (by decide : ∀ c d : Fin 2, d ≠ 1 → (c ≠ 1 ↔ c = d)) _ _ hi
    simp only [matchRow, eval_both, h, ih, List.forall_mem_cons]

def table (is : List I) : List (I → Fin 2) → Formula I
  | [] => zero
  | a :: as => either (matchRow a is) (table is as)

theorem table_correct (is : List I) (h : ∀ i, i ∈ is) (x : I → Fin 2)
    (rows : List (I → Fin 2)) : eval x (table is rows) = 1 ↔ x ∈ rows := by
  induction rows with
  | nil => simp [table, eval]
  | cons a as ih =>
    have e : (∀ i ∈ is, x i = a i) ↔ x = a :=
      ⟨fun g => funext fun i => g i (h i), fun g i _ => congrFun g i⟩
    rw [table, eval_either, matchRow_correct, e, ih, List.mem_cons]

theorem complete [Fintype I] (f : (I → Fin 2) → Fin 2) :
    ∃ t : Formula I, ∀ x, eval x t = f x := by
  classical
  let is : List I := Finset.univ.toList
  let yes := Finset.univ.filter fun x : I → Fin 2 => f x = 1
  refine ⟨table is yes.toList, fun x => ?_⟩
  have h := table_correct is (by simp [is]) x yes.toList
  have e : eval x (table is yes.toList) = 1 ↔ f x = 1 := by simpa [yes] using h
  exact (by decide : ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b) _ _ e

end Formula
end Lookup
namespace Lookup
open PEqualBQP PEqualBQP.UniformLanguages

abbrev Code := List (ℕ × ℕ)

-- A block allocates one fresh wire at each consecutive destination.
def Holds (p : ℕ → ℕ × ℕ → Prop) (b : ℕ) : Code → Prop
  | [] => True
  | g :: gs => p b g ∧ Holds p (b + 1) gs

theorem holds_append (p : ℕ → ℕ × ℕ → Prop) (b : ℕ) (u v : Code) :
    Holds p b (u ++ v) ↔ Holds p b u ∧ Holds p (b + u.length) v := by
  induction u generalizing b with
  | nil => simp [Holds]
  | cons a u ih =>
    simp only [List.cons_append, Holds, ih, List.length_cons, and_assoc]
    rw [show b + 1 + u.length = b + (u.length + 1) by omega]

theorem holds_at {p : ℕ → ℕ × ℕ → Prop} {b : ℕ} {gs : Code} (h : Holds p b gs)
    (i : ℕ) (hi : i < gs.length) : p (b + i) gs[i] := by
  induction gs generalizing i b with
  | nil => simp at hi
  | cons g gs ih =>
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [List.getElem_cons_succ, show b + i.succ = b + 1 + i by omega]
      exact ih h.2 i (by simpa using hi)

def Before (b : ℕ) (g : ℕ × ℕ) := g.1 < b ∧ g.2 < b
def Satisfies (v : ℕ → Fin 2) (b : ℕ) (g : ℕ × ℕ) :=
  v b = 1 - v g.1 * v g.2

namespace Formula

variable {I : Type}

def cost : Formula I → ℕ
  | .zero | .key _ => 0
  | .nand a b => cost a + cost b + 1

def output (r : I → ℕ) (z start : ℕ) : Formula I → ℕ
  | .zero => z
  | .key i => r i
  | .nand a b => start + cost a + cost b

def emit (r : I → ℕ) (z start : ℕ) : Formula I → Code
  | .zero | .key _ => []
  | .nand a b => emit r z start a ++ emit r z (start + cost a) b ++
      [(output r z start a, output r z (start + cost a) b)]

variable (r : I → ℕ) (z start : ℕ)

@[simp] theorem emit_length (t : Formula I) :
    (emit r z start t).length = cost t := by
  induction t generalizing start <;> simp [emit, cost, Nat.add_assoc, *]

theorem output_lt (t : Formula I) (hz : z < start) (hr : ∀ i, r i < start) :
    output r z start t < start + cost t := by
  cases t with
  | zero => exact hz
  | key i => exact hr i
  | nand a b => simp only [output, cost]; omega

theorem emit_before (t : Formula I) (hz : z < start) (hr : ∀ i, r i < start) :
    Holds Before start (emit r z start t) := by
  induction t generalizing start with
  | zero | key => exact True.intro
  | nand a b ha hb =>
    have hz' : z < start + cost a := by omega
    have hr' : ∀ i, r i < start + cost a := fun i => by have := hr i; omega
    rw [emit, holds_append, holds_append, List.length_append, emit_length, emit_length]
    refine ⟨⟨ha start hz hr, hb _ hz' hr'⟩, ⟨⟨?_, ?_⟩, trivial⟩⟩
    · have := output_lt r z start a hz hr
      omega
    · have := output_lt r z (start + cost a) b hz' hr'
      omega

theorem emit_value (t : Formula I) (v : ℕ → Fin 2) (hz : v z = 0)
    (h : Holds (Satisfies v) start (emit r z start t)) :
    v (output r z start t) = eval (v ∘ r) t := by
  induction t generalizing start with
  | zero => exact hz
  | key => rfl
  | nand a b ha hb =>
    rw [emit, holds_append, holds_append, List.length_append, emit_length, emit_length] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    have last := h₃.1
    simp only [Satisfies, ← Nat.add_assoc, ha start h₁, hb (start + cost a) h₂] at last
    exact last

-- Copy even a bare input or constant into a known final destination.
def block (t : Formula I) : Code :=
  let q := output r z start t
  let j := start + cost t
  emit r z start t ++ [(q,q),(j,j)]

@[simp] theorem block_length (t : Formula I) :
    (block r z start t).length = cost t + 2 := by simp [block]

theorem block_before (t : Formula I) (hz : z < start) (hr : ∀ i, r i < start) :
    Holds Before start (block r z start t) := by
  unfold block
  rw [holds_append, emit_length]
  have h := output_lt r z start t hz hr
  exact ⟨emit_before r z start t hz hr, ⟨h,h⟩, ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩, trivial⟩

theorem block_value (t : Formula I) (v : ℕ → Fin 2) (hz : v z = 0)
    (h : Holds (Satisfies v) start (block r z start t)) :
    v (start + cost t + 1) = eval (v ∘ r) t := by
  unfold block at h
  rw [holds_append, emit_length] at h
  have h₁ := h.2.1
  have h₂ := h.2.2.1
  simp only [Satisfies] at h₁ h₂
  rw [h₂, h₁, emit_value r z start t v hz h.1]
  exact (by decide : ∀ a : Fin 2, 1 - (1 - a*a)*(1 - a*a) = a) _

end Formula
end Lookup

namespace LocalEncoding

open ClockedHead Lookup PEqualBQP.UniformLanguages

variable {s r : ℕ}

-- The first symbol bit (false) marks presence and the second (true) marks a one.
def bit (x : Bool) : Fin 2 := if x then 1 else 0

def symbol (h : Option Bool) (b : Bool) : Fin 2 :=
  if b then bit (h.getD false) else bit h.isSome

def readSymbol (x : Bool → Fin 2) : Option Bool :=
  if x false = 1 then some (decide (x true = 1)) else none

theorem read_symbol (h : Option Bool) : readSymbol (symbol h) = h := by
  cases h with
  | none => rfl
  | some b => cases b <;> rfl

theorem symbol_true (h : Option Bool) : symbol h true = 1 ↔ h = some true := by
  cases h with
  | none => decide
  | some b => cases b <;> decide

def oneHot (q i : Fin (s + 1)) : Fin 2 := if i = q then 1 else 0

theorem oneHot_injective : Function.Injective (@oneHot s) := by
  intro q q' h
  have eq := congrFun h q
  simpa [oneHot] using eq

noncomputable def readQ (x : Fin (s + 1) → Fin 2) : Fin (s + 1) :=
  Function.invFun oneHot x

theorem read_q (q : Fin (s + 1)) : readQ (oneHot q) = q :=
  Function.leftInverse_invFun oneHot_injective q

-- Number of input bits: (s + 1) + 2 for control, and seven more for a cell.
abbrev Ctrl (s : ℕ) := Fin (s + 1) ⊕ Bool
abbrev Cell (s : ℕ) := Ctrl s ⊕ (Unit ⊕ (Fin 3 × Bool))

def ctrlInput (q : Fin (s + 1)) (h : Option Bool) : Ctrl s → Fin 2 :=
  Sum.elim (oneHot q) (symbol h)

def cellInput (q : Fin (s + 1)) (h : Option Bool) (center : Bool)
    (nearby : Fin 3 → Option Bool) : Cell s → Fin 2 :=
  Sum.elim (ctrlInput q h)
    (Sum.elim (fun _ => bit center) (fun p => symbol (nearby p.1) p.2))

noncomputable def ctrlTable (M : Machine s) (i : Fin (s + 1)) (x : Ctrl s → Fin 2) : Fin 2 :=
  oneHot (nextQ M (readQ (fun j => x (.inl j))) (readSymbol (fun b => x (.inr b)))) i

noncomputable def cellTable (M : Machine s) (b : Bool) (x : Cell s → Fin 2) : Fin 2 :=
  let q := readQ (fun j => x (.inl (.inl j)))
  let h := readSymbol (fun k => x (.inl (.inr k)))
  let center := decide (x (.inr (.inl ())) = 1)
  let read (d : Fin 3) := readSymbol (fun k => x (.inr (.inr (d, k))))
  symbol (cell M q h center (read 0) (read 1) (read 2)) b

noncomputable def ctrlFormula (M : Machine s) (i : Fin (s + 1)) : Formula (Ctrl s) :=
  (Formula.complete (ctrlTable M i)).choose

noncomputable def cellFormula (M : Machine s) (b : Bool) : Formula (Cell s) :=
  (Formula.complete (cellTable M b)).choose

theorem ctrl_correct (M : Machine s) (i q : Fin (s + 1)) (h : Option Bool) :
    Formula.eval (ctrlInput q h) (ctrlFormula M i) = oneHot (nextQ M q h) i := by
  rw [ctrlFormula, (Formula.complete (ctrlTable M i)).choose_spec]
  change oneHot (nextQ M (readQ (oneHot q)) (readSymbol (symbol h))) i = _
  rw [read_q, read_symbol]

theorem cell_correct (M : Machine s) (b : Bool) (q : Fin (s + 1)) (h : Option Bool)
    (center : Bool) (nearby : Fin 3 → Option Bool) :
    Formula.eval (cellInput q h center nearby) (cellFormula M b) =
      symbol (cell M q h center (nearby 0) (nearby 1) (nearby 2)) b := by
  rw [cellFormula, (Formula.complete (cellTable M b)).choose_spec]
  change symbol (cell M (readQ (oneHot q)) (readSymbol (symbol h)) (decide (bit center = 1))
    (readSymbol (symbol (nearby 0))) (readSymbol (symbol (nearby 1)))
    (readSymbol (symbol (nearby 2)))) b = _
  have hc : decide (bit center = 1) = center := by cases center <;> rfl
  rw [read_q, read_symbol, hc, read_symbol, read_symbol, read_symbol]

-- The very same templates are used in every layer and every tape position.
theorem fixed_cost (M : Machine s)
    (chargeQ : Formula (Ctrl s) → ℕ) (chargeCell : Formula (Cell s) → ℕ) :
    ∃ A B : ℕ, (∀ i, chargeQ (ctrlFormula M i) ≤ A) ∧
      (∀ b, chargeCell (cellFormula M b) ≤ B) := by
  refine ⟨Finset.univ.sup (fun i => chargeQ (ctrlFormula M i)),
          Finset.univ.sup (fun b => chargeCell (cellFormula M b)), ?_, ?_⟩
  · intro i
    exact Finset.le_sup (f := fun j => chargeQ (ctrlFormula M j)) (Finset.mem_univ i)
  · intro b
    exact Finset.le_sup (f := fun k => chargeCell (cellFormula M k)) (Finset.mem_univ b)

-- Each lookup port reads an existing wire or a fixed Boolean.
abbrev BandKey (s r : ℕ) := Fin (s+1) ⊕ (Fin (2*r+1) × Bool)
abbrev Signals (s r : ℕ) := BandKey s r → Fin 2
abbrev Source (I : Type) := Bool ⊕ I

def readSource {I : Type} (x : I → Fin 2) : Source I → Fin 2 := Sum.elim bit x

def encode (v : Band s r) : Signals s r :=
  Sum.elim (oneHot v.1) (fun p => symbol (v.2 p.1) p.2)

def ctrlWire (r : ℕ) : Ctrl s → BandKey s (r+1)
  | .inl i => .inl i
  | .inr b => .inr (⟨r+1, by omega⟩, b)

def cellWire (r : ℕ) (j : Fin (2*r+1)) : Cell s → Source (BandKey s (r+1))
  | .inl i => .inr (ctrlWire r i)
  | .inr (.inl _) => .inl (decide (j.val = r))
  | .inr (.inr (d, b)) => .inr (.inr (⟨j.val + d.val, by omega⟩, b))

theorem ctrl_ports (v : Band s (r+1)) :
    (encode v ∘ ctrlWire r) = ctrlInput v.1 (v.2 ⟨r+1, by omega⟩) := by
  funext p
  cases p <;> rfl

theorem cell_ports (v : Band s (r+1)) (j : Fin (2*r+1)) :
    (readSource (encode v) ∘ cellWire r j) =
      cellInput v.1 (v.2 ⟨r+1, by omega⟩) (decide (j.val = r))
        (fun d => v.2 ⟨j.val + d.val, by omega⟩) := by
  funext p
  rcases p with (i | b) | u | ⟨d, b⟩ <;> rfl

noncomputable def layer (M : Machine s) (r : ℕ) (x : Signals s (r+1)) :
    Signals s r
  | .inl i => Formula.eval (x ∘ ctrlWire r) (ctrlFormula M i)
  | .inr (j,b) => Formula.eval (readSource x ∘ cellWire r j) (cellFormula M b)

theorem layer_correct (M : Machine s) (r : ℕ) (v : Band s (r+1)) :
    layer M r (encode v) = encode (down M r v) := by
  funext p
  rcases p with i | ⟨j, b⟩
  · rw [layer, ctrl_ports, ctrl_correct]
    rfl
  · rw [layer, cell_ports, cell_correct]
    rfl

-- Initial wiring reads only constants and those input bits in the available band.
def loadWire (s r n : ℕ) : BandKey s r → Source (Fin n)
  | .inl i => .inl (decide (i = 0))
  | .inr (j, b) =>
    if j.val < r then .inl false
    else if h : j.val - r < n then
      if b then .inr ⟨j.val - r, h⟩ else .inl true
    else .inl false

def wordBits (x : Word) : Fin x.length → Fin 2 := fun i => bit (x.get i)

theorem load_correct (s r : ℕ) (x : Word) :
    (readSource (wordBits x) ∘ loadWire s r x.length) = encode (load s r x) := by
  funext p
  rcases p with i | ⟨j,b⟩
  · change bit (decide (i = 0)) = oneHot (0 : Fin (s+1)) i
    simp [bit, oneHot]
  · change readSource (wordBits x) (loadWire s r x.length (.inr (j,b))) =
      symbol (if j.val < r then none else x[j.val - r]?) b
    by_cases left : j.val < r
    · rw [loadWire, ite_eq_left left, ite_eq_left left]
      cases b <;> rfl
    · rw [loadWire, ite_eq_right left, ite_eq_right left]
      by_cases inside : j.val - r < x.length
      · rw [dite_eq_left inside, List.getElem?_eq_getElem inside]
        cases b <;> rfl
      · rw [dite_eq_right inside, List.getElem?_eq_none (Nat.le_of_not_gt inside)]
        cases b <;> rfl

noncomputable def runBits (M : Machine s) : (r : ℕ) → Signals s r → Fin 2
  | 0, x => x (.inr (0, true))
  | r+1, x => runBits M r (layer M r x)

theorem run_correct (M : Machine s) (r : ℕ) (v : Band s r) :
    runBits M r (encode v) = symbol (simulate M r v) true := by
  induction r with
  | zero => rfl
  | succ r ih => rw [runBits, layer_correct, ih, simulate]

noncomputable def circuitBit (M : Machine s) (t n : ℕ) (x : Fin n → Fin 2) : Fin 2 :=
  runBits M t (readSource x ∘ loadWire s t n)

theorem circuitBit_correct (M : Machine s) (t : ℕ) (x : Word) :
    circuitBit M t x.length (wordBits x) = 1 ↔ simulate M t (load s t x) = some true := by
  rw [circuitBit, load_correct, run_correct, symbol_true]

theorem circuitBit_decides (M : Machine s) (t : ℕ) (x : Word) (b : Bool)
    (h : OutputsWithin M x [b] t) : circuitBit M t x.length (wordBits x) = bit b := by
  rw [circuitBit, load_correct, run_correct, simulate_correct M x b t h]
  rfl

end LocalEncoding

namespace BandCompiler

open LocalEncoding Lookup PEqualBQP.UniformLanguages

def pins {I : Type} (z : ℕ) (r : I → ℕ) : Source I → ℕ :=
  Sum.elim (fun b => if b then z+1 else z) r

theorem pins_eval {I : Type} (z : ℕ) (r : I → ℕ) (v : ℕ → Fin 2)
    (hz : v z = 0) (ho : v (z+1) = 1) : v ∘ pins z r = readSource (v ∘ r) := by
  funext p
  rcases p with (_ | _) | i
  · exact hz
  · exact ho
  · rfl

theorem pins_before {I : Type} {z start : ℕ} {r : I → ℕ}
    (hz : z+1 < start) (hr : ∀ i, r i < start) : ∀ p : Source I, pins z r p < start := by
  rintro ((_ | _) | i)
  · exact Nat.lt_trans (Nat.lt_succ_self z) hz
  · exact hz
  · exact hr i

-- A single destination reuses the same finite template at every radius.
theorem single {s : ℕ} (M : Machine s) :
    ∃ D : ℕ, ∀ (t z start : ℕ) (r : BandKey s (t+1) → ℕ),
      z+1 < start → (∀ i, r i < start) → ∀ j : BandKey s t,
        ∃ (c : Code) (o : ℕ), c.length ≤ D ∧ Holds Before start c ∧
          o < start + c.length ∧ ∀ v : ℕ → Fin 2, v z = 0 → v (z+1) = 1 →
            Holds (Satisfies v) start c → v o = layer M t (v ∘ r) j := by
  obtain ⟨A, B, hA, hB⟩ := fixed_cost M Formula.cost Formula.cost
  refine ⟨max A B + 2, ?_⟩
  intro t z start r hz hr j
  have hzero : z < start := Nat.lt_trans (Nat.lt_succ_self z) hz
  rcases j with i | ⟨j, b⟩
  · let w := r ∘ ctrlWire t
    let f := ctrlFormula M i
    refine ⟨Formula.block w z start f, start + f.cost + 1, ?_,
      Formula.block_before w z start f hzero (fun k => hr (ctrlWire t k)), ?_, ?_⟩
    · rw [Formula.block_length]
      exact Nat.add_le_add_right (le_trans (hA i) (le_max_left A B)) 2
    · rw [Formula.block_length]
      omega
    · intro v hv _ hc
      exact Formula.block_value w z start f v hv hc
  · let w := pins z r ∘ cellWire t j
    let f := cellFormula M b
    have hw : ∀ k, w k < start := fun k => pins_before hz hr (cellWire t j k)
    refine ⟨Formula.block w z start f, start + f.cost + 1, ?_,
      Formula.block_before w z start f hzero hw, ?_, ?_⟩
    · rw [Formula.block_length]
      exact Nat.add_le_add_right (le_trans (hB b) (le_max_right A B)) 2
    · rw [Formula.block_length]
      omega
    · intro v hv ho hc
      rw [Formula.block_value w z start f v hv hc, layer]
      change Formula.eval ((v ∘ pins z r) ∘ cellWire t j) f = _
      rw [pins_eval z r v hv ho]

end BandCompiler

namespace BandCompiler
open Lookup

-- Join the computations for a finite set of outputs. Each output reads only
-- the immutable incoming wires. Duplication of keys would also be harmless.
theorem collect {J : Type} [Fintype J] (z start D : ℕ) (f : (ℕ → Fin 2) → J → Fin 2)
    (one : ∀ b, start ≤ b → ∀ j : J, ∃ (c : Code) (o : ℕ),
      c.length ≤ D ∧ Holds Before b c ∧ o < b + c.length ∧
      ∀ v : ℕ → Fin 2, v z = 0 → v (z+1) = 1 → Holds (Satisfies v) b c → v o = f v j) :
    ∃ (c : Code) (r : J → ℕ), c.length ≤ Fintype.card J * D ∧ Holds Before start c ∧
      (∀ j, r j < start + c.length) ∧ ∀ v : ℕ → Fin 2,
      v z = 0 → v (z+1) = 1 → Holds (Satisfies v) start c → v ∘ r = f v := by
  classical
  have gather (js : List J) (b : ℕ) (hb : start ≤ b) :
      ∃ (c : Code) (r : J → ℕ), c.length ≤ js.length * D ∧ Holds Before b c ∧
        (∀ j ∈ js, r j < b + c.length) ∧ ∀ v : ℕ → Fin 2,
        v z = 0 → v (z+1) = 1 → Holds (Satisfies v) b c → ∀ j ∈ js, v (r j) = f v j := by
    induction js generalizing b with
    | nil => exact ⟨[], fun _ => 0, by simp, trivial, by simp, by simp⟩
    | cons j js ih =>
      obtain ⟨a, o, ha, ba, ho, va⟩ := one b hb j
      obtain ⟨c, r, hc, bc, hr, vc⟩ := ih (b+a.length) (by omega)
      refine ⟨a ++ c, (fun k => if k = j then o else r k), ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_cons, Nat.succ_mul]
        omega
      · exact (holds_append Before b a c).mpr ⟨ba,bc⟩
      · intro k hk
        rw [List.length_append]
        dsimp only
        split
        · omega
        · rename_i ne
          have := hr k ((List.mem_cons.mp hk).resolve_left ne)
          omega
      · intro v hz hu hv k hk
        obtain ⟨h₁,h₂⟩ := (holds_append _ _ _ _).mp hv
        dsimp only
        split
        · rename_i eq
          subst k
          exact va v hz hu h₁
        · rename_i ne
          exact vc v hz hu h₂ k ((List.mem_cons.mp hk).resolve_left ne)
  obtain ⟨c,r,hc,bc,hr,hv⟩ := gather Finset.univ.toList start le_rfl
  refine ⟨c,r,by simpa using hc,bc,fun j => hr j (by simp),?_⟩
  intro v hz hu h
  exact funext fun j => hv v hz hu h j (by simp)
end BandCompiler

namespace BandSize

open PEqualBQP.UniformLanguages

def budget (s D : ℕ) : ℕ → ℕ
  | 0 => 2
  | t+1 => budget s D t + ((s+1)+(2*t+1)*2)*D

theorem closed (s D t : ℕ) :
    budget s D t = 2 + (t * (s + 1) + 2 * t^2) * D := by
  induction t with
  | zero => simp [budget]
  | succ t ih => rw [budget, ih]; ring

theorem poly (F : ∀ n, Program Nand n) (s D c k : ℕ)
    (hg : ∀ n, (F n).gates.length ≤ 1 + budget s D (c * (n + 1)^k))
    (ha : ∀ n, (F n).ancillas = (F n).gates.length + 1) : PolySize F := by
  refine ⟨8 + 2 * (c * (s + 1) + 2 * c^2) * D, max 1 (2*k), fun n => ?_⟩
  let B := (n+1)^(max 1 (2*k))
  have hn : n + 1 ≤ B := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left 1 (2*k))
  have hk : (n+1)^k ≤ B := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have hk2 : ((n+1)^k)^2 ≤ B := by
    rw [← pow_mul, Nat.mul_comm k 2]
    exact Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right 1 (2*k))
  have hu : (c * (n+1)^k * (s+1) + 2 * (c * (n+1)^k)^2) * D ≤
      (c * (s+1) + 2 * c^2) * D * B := by
    calc
      _ = (c * (s+1) * (n+1)^k + 2 * c^2 * ((n+1)^k)^2) * D := by ring
      _ ≤ (c * (s+1) * B + 2 * c^2 * B) * D := by
        exact Nat.mul_le_mul_right D (Nat.add_le_add (Nat.mul_le_mul_left _ hk)
          (Nat.mul_le_mul_left _ hk2))
      _ = _ := by ring
  have h := hg n
  rw [closed] at h
  have hwork := ha n
  change n + (F n).ancillas + (F n).gates.length ≤
    (8 + 2 * (c * (s + 1) + 2 * c^2) * D) * B
  rw [show (8 + 2 * (c * (s + 1) + 2 * c^2) * D) * B =
      8 * B + 2 * ((c * (s+1) + 2 * c^2) * D * B) by ring]
  omega

end BandSize

namespace Lookup
open PEqualBQP PEqualBQP.UniformLanguages ClockedHead

-- The order proof supplies exactly the two finite index bounds needed by Wiring.
def toWiring {n : ℕ} (code : Code) (h : Holds Before (n+1) code) :
    Wiring n code.length :=
  fun i =>
    (⟨code[i.val].1, (holds_at h i.val i.isLt).1⟩,
     ⟨code[i.val].2, (holds_at h i.val i.isLt).2⟩)

-- A fresh assignment extends every given prefix, regardless of unallocated wires.
theorem extend {b : ℕ} {code : Code} (h : Holds Before b code) (u : ℕ → Fin 2) :
    ∃ v : ℕ → Fin 2, (∀ j, j < b → v j = u j) ∧ Holds (Satisfies v) b code := by
  induction code generalizing b u with
  | nil => exact ⟨u, fun _ _ => rfl, trivial⟩
  | cons g gs ih =>
    let w := Function.update u b (1 - u g.1 * u g.2)
    obtain ⟨v, hv, ht⟩ := ih h.2 w
    have hvu (j : ℕ) (hj : j < b) : v j = u j := by
      rw [hv j (by omega)]
      exact Function.update_of_ne (Nat.ne_of_lt hj) _ _
    refine ⟨v, hvu, ?_, ht⟩
    unfold Satisfies
    rw [hvu g.1 h.1.1, hvu g.2 h.1.2, hv b (by omega)]
    exact Function.update_self _ _ _

theorem toWiring_equations {n : ℕ} {code : Code} (h : Holds Before (n+1) code)
    {v : ℕ → Fin 2} (hv : Holds (Satisfies v) (n+1) code) :
    GateEquations (toWiring code h) (fun j => v j.val) := by
  intro i
  exact holds_at hv i.val i.isLt

-- The full assignment on natural-numbered wires agrees with the frozen evaluator.
theorem code_run (x : Word) {code : Code} (h : Holds Before (x.length+1) code)
    (v : ℕ → Fin 2)
    (hin : ∀ j : Fin x.length, v j.val = if x[j.val] then 1 else 0)
    (hz : v x.length = 0) (hv : Holds (Satisfies v) (x.length+1) code) :
    runNand (assemble (toWiring code h)).gates (initial x (code.length+1)) =
      (fun i => v i.val) :=
  assemble_run_input x (toWiring code h) _ hin hz (toWiring_equations h hv)

theorem realize (x : Word) (code : Code) (h : Holds Before (x.length+1) code) :
    ∃ v : ℕ → Fin 2,
      (∀ j : Fin x.length, v j.val = if x[j.val] then 1 else 0) ∧
      v x.length = 0 ∧
      Holds (Satisfies v) (x.length+1) code ∧
      runNand (assemble (toWiring code h)).gates (initial x (code.length+1))
        (assemble (toWiring code h)).output = v (x.length + code.length) := by
  let u : ℕ → Fin 2 := fun i => if h : i < x.length then (if x[i] then 1 else 0) else 0
  obtain ⟨v, hp, hv⟩ := extend h u
  have hin (j : Fin x.length) : v j.val = if x[j.val] then 1 else 0 := by
    rw [hp _ (by omega)]
    simp only [u, dite_eq_left j.isLt]
  have hz : v x.length = 0 := by
    rw [hp _ (by omega)]
    simp [u]
  refine ⟨v, hin, hz, hv, ?_⟩
  rw [code_run x h v hin hz hv]
  rfl

end Lookup

namespace BandCompiler
open Lookup ClockedHead LocalEncoding BandSize PEqualBQP.UniformLanguages

variable {s : ℕ}

theorem layers (M : Machine s) :
    ∃ D : ℕ, ∀ (t z b : ℕ) (r : BandKey s t → ℕ), z+1 < b → (∀ j, r j < b) →
      ∃ c : Code, c.length ≤ budget s D t ∧ Holds Before b c ∧
        ∀ v : ℕ → Fin 2, v z = 0 → v (z+1) = 1 → Holds (Satisfies v) b c →
          v (b + c.length - 1) = runBits M t (v ∘ r) := by
  obtain ⟨D, one⟩ := single M
  refine ⟨D, ?_⟩
  intro t
  induction t with
  | zero =>
    intro z b r hz hr
    let a := r (.inr (0, true))
    have ha : a < b := hr _
    refine ⟨[(a,a),(b,b)], le_rfl, ⟨⟨ha,ha⟩, ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩, trivial⟩, ?_⟩
    intro v _ _ h
    have h₁ : v b = 1 - v a * v a := h.1
    have h₂ : v (b+1) = 1 - v b * v b := h.2.1
    change v (b+1) = v a
    rw [h₂,h₁]
    exact (by decide : ∀ x : Fin 2, 1 - (1-x*x)*(1-x*x) = x) _
  | succ t ih =>
    intro z b r hz hr
    obtain ⟨a, p, ha, ba, hp, va⟩ := collect z b D (fun v => layer M t (v ∘ r))
      (fun b' hb' => one t z b' r (by omega) (fun i => lt_of_lt_of_le (hr i) hb'))
    obtain ⟨c, hc, bc, vc⟩ := ih z (b+a.length) p (by omega) hp
    refine ⟨a ++ c, ?_, (holds_append _ _ _ _).mpr ⟨ba,bc⟩, ?_⟩
    · have card : Fintype.card (BandKey s t) = s + 1 + (2*t+1)*2 := by
        simp [BandKey, Fintype.card_sum, Fintype.card_prod]
      rw [card] at ha
      rw [List.length_append, budget]
      omega
    · intro v h₀ h₁ hv
      obtain ⟨hA,hC⟩ := (holds_append _ _ _ _).mp hv
      rw [List.length_append, ← Nat.add_assoc, vc v h₀ h₁ hC, va v h₀ h₁ hA, runBits]

theorem whole (M : Machine s) :
    ∃ D : ℕ, ∀ t n : ℕ, ∃ c : Code, c.length ≤ 1 + budget s D t ∧
      Holds Before (n+1) c ∧ ∀ v : ℕ → Fin 2, v n = 0 →
        Holds (Satisfies v) (n+1) c → v (n+c.length) = circuitBit M t n (v ∘ Fin.val) := by
  obtain ⟨D, build⟩ := layers M
  refine ⟨D, ?_⟩
  intro t n
  let a : Fin n → ℕ := Fin.val
  let r := pins n a ∘ loadWire s t n
  have hr : ∀ j, r j < n+2 := fun j => pins_before (by omega)
    (fun i : Fin n => show a i < n+2 from Nat.lt_trans i.isLt (by omega)) (loadWire s t n j)
  obtain ⟨c,hc,bc,vc⟩ := build t n (n+2) r (Nat.lt_succ_self _) hr
  refine ⟨(n,n) :: c, by rw [List.length_cons]; omega,
    ⟨⟨Nat.lt_succ_self _,Nat.lt_succ_self _⟩,bc⟩, ?_⟩
  intro v hz hv
  have hv1 : v (n+1) = 1 - v n * v n := hv.1
  have ho : v (n+1) = 1 := by simp [hv1, hz]
  have hports : v ∘ r = readSource (v ∘ a) ∘ loadWire s t n := by
    change (v ∘ pins n a) ∘ loadWire s t n = _
    rw [pins_eval n a v hz ho]
  rw [List.length_cons, show n + (c.length + 1) = n + 2 + c.length - 1 by omega,
      vc v hz ho hv.2, hports]
  rfl

end BandCompiler

namespace BandCompiler
open Lookup ClockedHead LocalEncoding BandSize PEqualBQP.UniformLanguages

-- Every length uses one program for all words of that length.
theorem compile_bounded {s : ℕ} (M : Machine s) (c k : ℕ) :
    ∃ (D : ℕ) (F : ∀ n, Program Nand n),
      PolySize F ∧ (∀ n, Fresh (F n)) ∧
      (∀ n, (F n).gates.length ≤ 1 + budget s D (c * (n+1)^k)) ∧
      ∀ x : Word, answer F x = circuitBit M (c * (x.length+1)^k) x.length (wordBits x) := by
  obtain ⟨D, all⟩ := whole M
  choose gs hn hb hv using fun n : ℕ => all (c * (n+1)^k) n
  let F := fun n => assemble (toWiring (gs n) (hb n))
  have lengths (n : ℕ) : (F n).gates.length = (gs n).length := assemble_length _
  have hg (n : ℕ) : (F n).gates.length ≤ 1 + budget s D (c * (n+1)^k) := by
    rw [lengths]
    exact hn n
  refine ⟨D, F, BandSize.poly F s D c k hg ?_, fun _ => assemble_fresh _, hg, ?_⟩
  · intro n
    rw [lengths]
    rfl
  · intro x
    obtain ⟨v,hi,hz,hs,ho⟩ := realize x (gs x.length) (hb x.length)
    have he : v ∘ (@Fin.val x.length) = wordBits x := funext hi
    exact ho.trans ((hv x.length v hz hs).trans (congrArg (circuitBit M _ x.length) he))

theorem poly_fresh (L : DecisionLanguage) (hL : L ∈ P) :
    ∃ F : ∀ n, Program Nand n, PolySize F ∧ (∀ n, Fresh (F n)) ∧
      ∀ x : Word, x ∈ L ↔ answer F x = 1 := by
  obtain ⟨f, ⟨s, M, c, k, ht⟩, hf⟩ := hL
  obtain ⟨D,F,hs,hfr,_,h⟩ := compile_bounded M c k
  refine ⟨F,hs,hfr,fun x => ?_⟩
  rw [h x, circuitBit_decides M (c * (x.length+1)^k) x (f x) (ht x), hf x]
  cases f x <;> decide

end BandCompiler

end PEqualBQP.Outside.L_child_c8b99b512803847ada2fa5ff2d6869fca187675b268c76901d854965a4aa9fd1

open PEqualBQP.Outside.L_child_c8b99b512803847ada2fa5ff2d6869fca187675b268c76901d854965a4aa9fd1

theorem PEqualBQP.Outside.L_child_c8b99b512803847ada2fa5ff2d6869fca187675b268c76901d854965a4aa9fd1 :
    ∀ x1 ∈ PEqualBQP.UniformLanguages.P, ∃ (x3 : (x3 : ℕ) → PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.Nand x3), PEqualBQP.UniformLanguages.PolySize x3 ∧ ∀ (x4 : PEqualBQP.UniformLanguages.Word), x4 ∈ x1 ↔ PEqualBQP.UniformLanguages.answer x3 x4 = (1 : Fin (2 : ℕ)) := by
  intro L hL
  obtain ⟨F, hs, _, ha⟩ := BandCompiler.poly_fresh L hL
  exact ⟨F, hs, ha⟩
