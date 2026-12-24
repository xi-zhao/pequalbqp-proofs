import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_child_8babc666f1e88ed71a08def9205e4c3e93c14344b1ef5d78d8d433f1a7c0e227

open PEqualBQP.UniformLanguages Turing

private abbrev Cfg (s : ℕ) := TM0.Cfg (Option Bool) (Fin (s + 1))
private abbrev Half := ListBlank (Option Bool)
private abbrev tick {s : ℕ} (M : Machine s) (v : Option (Cfg s)) := v.bind (TM0.step M)

-- The old states retain their numbers. States s+1 through s+7 store a saturated
-- counter, and s+8 halts on every symbol.
private def old {s : ℕ} (q : Fin (s + 1)) : Fin (s + 8 + 1) := ⟨q.val, by omega⟩
private def count (s i : ℕ) : Fin (s + 8 + 1) := ⟨s + 1 + min i 6, by omega⟩
private def stop (s : ℕ) : Fin (s + 8 + 1) := ⟨s + 8, by omega⟩
private def liftCfg {s : ℕ} (z : Cfg s) : Cfg (s + 8) := ⟨old z.q, z.Tape⟩

private def post {s : ℕ} (M : Machine s) : Machine (s + 8) := fun q a =>
  if h : q.val < s + 1 then
    match M ⟨q.val, h⟩ a with
    | some (r, act) => some (old r, act)
    | none => some (count s 0, .write a)
  else if q.val < s + 8 then
    match a with
    | some true => some (count s (q.val - (s + 1) + 1), .move .right)
    | _ => some (stop s, .write (some (decide (s + 7 ≤ q.val))))
  else none

private theorem read_one {s : ℕ} (M : Machine s) (i : ℕ) :
    post M (count s i) (some true) = some (count s (i + 1), .move .right) := by
  have ha : ¬ (count s i).val < s + 1 := by simp only [count]; omega
  have hb : (count s i).val < s + 8 := by simp only [count]; omega
  have hc : count s ((count s i).val - (s + 1) + 1) = count s (i + 1) := by
    apply Fin.ext
    simp only [count]
    omega
  simp only [post, dite_eq_right ha, ite_eq_left hb, hc]

private theorem read_end {s : ℕ} (M : Machine s) (i : ℕ) :
    post M (count s i) (some false) = some (stop s, .write (some (decide (6 ≤ i)))) := by
  have ha : ¬ (count s i).val < s + 1 := by simp only [count]; omega
  have hb : (count s i).val < s + 8 := by simp only [count]; omega
  have hc : s + 7 ≤ (count s i).val ↔ 6 ≤ i := by simp only [count]; omega
  simp only [post, dite_eq_right ha, ite_eq_left hb, hc]

private theorem stopped {s : ℕ} (M : Machine s) (a : Option Bool) :
    post M (stop s) a = none := by
  have ha : ¬ (stop s).val < s + 1 := by simp only [stop]; omega
  have hb : ¬ (stop s).val < s + 8 := by simp only [stop]; omega
  simp only [post, dite_eq_right ha, ite_eq_right hb]

-- Each source step extends the possibly nonblank part to the right by at most one.
private def clearFrom (T : Tape (Option Bool)) (n : ℕ) : Prop :=
  ∀ i : ℕ, n ≤ i → T.nth (i : ℤ) = none

private theorem advance {s : ℕ} (M : Machine s) (u v : Cfg s) (n : ℕ)
    (h : TM0.step M u = some v) (hc : clearFrom u.Tape n) :
    TM0.step (post M) (liftCfg u) = some (liftCfg v) ∧ clearFrom v.Tape (n + 1) := by
  simp only [TM0.step, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨r, act⟩, hm, rfl⟩
  constructor
  · have hs : post M (old u.q) u.Tape.head = some (old r, act) := by
      simp [post, old, u.q.isLt, hm]
    change (post M (old u.q) u.Tape.head).map _ = _
    rw [hs]
    cases act <;> rfl
  · intro i hi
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

private theorem simulate {s : ℕ} (M : Machine s) (w : Word) (k : ℕ) (z : Cfg s)
    (h : (tick M)^[k] (some (TM0.init (w.map some))) = some z) :
    (tick (post M))^[k] (some (TM0.init (w.map some))) = some (liftCfg z) ∧
      clearFrom z.Tape (w.length + k) := by
  induction k generalizing z with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst z
    refine ⟨rfl, ?_⟩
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
      obtain ⟨pre, hc⟩ := ih u ht
      obtain ⟨hs, hb⟩ := advance M u z _ h hc
      refine ⟨?_, hb⟩
      rw [Function.iterate_succ_apply', pre]
      exact hs

private def fieldTape (m : ℕ) : Half := ListBlank.mk ((field m).map some)

private theorem terminator (m : ℕ) : (fieldTape m).nth m = some false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hh : fieldTape (m + 1) = (fieldTape m).cons (some true) := by
      simp [fieldTape, field, List.replicate_succ]
    rw [hh, ListBlank.nth_succ, ListBlank.tail_cons, ih]

private def pos (s i : ℕ) (l : Half) (m : ℕ) : Cfg (s + 8) :=
  ⟨count s i, Tape.mk' l (fieldTape m)⟩

private theorem scan {s : ℕ} (M : Machine s) (m i : ℕ) (l : Half) :
    ∃ l', (tick (post M))^[m] (some (pos s i l m)) = some (pos s (i + m) l' 0) := by
  induction m generalizing i l with
  | zero => exact ⟨l, rfl⟩
  | succ m ih =>
    have hs : tick (post M) (some (pos s i l (m + 1))) =
        some (pos s (i + 1) (l.cons (some true)) m) := by
      have hh : fieldTape (m + 1) = ListBlank.mk (some true :: (field m).map some) := by
        simp [fieldTape, field, List.replicate_succ]
      unfold pos
      rw [hh]
      change (post M (count s i) (some true)).map _ = _
      rw [read_one]
      rfl
    rw [Function.iterate_succ_apply, hs]
    rw [show i + (m + 1) = i + 1 + m by omega]
    exact ih (i + 1) (l.cons (some true))

private theorem convert {s : ℕ} (M : Machine s) (w : Word) (m t : ℕ)
    (h : OutputsWithin M w (field m) t) :
    OutputsWithin (post M) w [decide (6 ≤ m)] (2 * t + w.length + 2) := by
  rcases h with ⟨z, ⟨⟨⟨k, he⟩, hle⟩⟩, halt, hr⟩
  obtain ⟨sim, hc⟩ := simulate M w k z he
  change z.Tape.right₀ = fieldTape m at hr
  have hlen : m < w.length + k := by
    by_contra! hge
    have hx := hc m hge
    rw [← Tape.right₀_nth, hr, terminator] at hx
    cases hx
  have hm : M z.q z.Tape.head = none := by
    simpa only [TM0.step, Option.map_eq_none_iff] using halt
  have start : tick (post M) (some (liftCfg z)) = some (pos s 0 z.Tape.left m) := by
    have hs : post M (old z.q) z.Tape.head = some (count s 0, .write z.Tape.head) := by
      simp [post, old, z.q.isLt, hm]
    change (post M (old z.q) z.Tape.head).map _ = _
    rw [hs]
    change some (⟨count s 0, z.Tape.write z.Tape.head⟩ : Cfg (s + 8)) = _
    rw [Tape.write_self]
    unfold pos
    rw [← hr, Tape.mk'_left_right₀]
  obtain ⟨l, hs⟩ := scan M m 0 z.Tape.left
  rw [Nat.zero_add] at hs
  let last : Cfg (s + 8) := ⟨stop s, ⟨some (decide (6 ≤ m)), l, ListBlank.mk []⟩⟩
  have hd : tick (post M) (some (pos s m l 0)) = some last := by
    change (post M (count s m) (some false)).map _ = _
    rw [read_end]
    rfl
  change k ≤ t at hle
  have ht : m + (k + 1) + 1 ≤ 2 * t + w.length + 2 := by omega
  refine ⟨last, ⟨⟨⟨m + (k + 1) + 1, ?_⟩, ht⟩⟩, ?_, rfl⟩
  · change (tick (post M))^[m + (k + 1) + 1] (some (TM0.init (w.map some))) = some last
    rw [Function.iterate_succ_apply', Function.iterate_add_apply,
        Function.iterate_succ_apply' _ k, sim, start, hs]
    exact hd
  · change (post M (stop s) _).map _ = none
    simp only [stopped, Option.map_none]

private theorem clock (c k n : ℕ) :
    2 * (c * (n + 1) ^ k) + n + 2 ≤ (2 * c + 2) * (n + 1) ^ (k + 1) := by
  have h1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  have h2 : (n + 1) ^ k ≤ (n + 1) ^ (k + 1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h3 : n + 1 ≤ (n + 1) ^ (k + 1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ h1
  have h4 := Nat.mul_le_mul_left c h2
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

private theorem threshold {ι : Type} (a : ι → Word) (m : ι → ℕ)
    (h : PolyTransduces a (fun i => field (m i))) :
    PolyTransduces a (fun i => [decide (6 ≤ m i)]) := by
  obtain ⟨s, M, c, k, hh⟩ := h
  refine ⟨s + 8, post M, 2 * c + 2, k + 1, fun i => ?_⟩
  obtain ⟨z, ⟨⟨ev, hle⟩⟩, hhalt, hright⟩ := convert M (a i) (m i) _ (hh i)
  exact ⟨z, ⟨⟨ev, le_trans hle (clock c k (a i).length)⟩⟩, hhalt, hright⟩

end PEqualBQP.Outside.L_child_8babc666f1e88ed71a08def9205e4c3e93c14344b1ef5d78d8d433f1a7c0e227

theorem PEqualBQP.Outside.L_child_8babc666f1e88ed71a08def9205e4c3e93c14344b1ef5d78d8d433f1a7c0e227 :
    ∀ (x1 : Type) (x2 : x1 → PEqualBQP.UniformLanguages.Word) (x3 : x1 → ℕ), (PEqualBQP.UniformLanguages.PolyTransduces x2 fun (x4 : x1) => PEqualBQP.UniformLanguages.field (x3 x4)) → PEqualBQP.UniformLanguages.PolyTransduces x2 fun (x5 : x1) => [Decidable.decide ((6 : ℕ) ≤ x3 x5)] := by
  intro ι a m h
  exact PEqualBQP.Outside.L_child_8babc666f1e88ed71a08def9205e4c3e93c14344b1ef5d78d8d433f1a7c0e227.threshold a m h
