import Mathlib.Tactic.FinCases
import Mathlib.Tactic
import PEqualBQP.Defs

open PEqualBQP PEqualBQP.UniformLanguages

namespace PEqualBQP.Outside.L_fnd_35

-- Read the column indexed by x. The control is unchanged, so the only
-- possible output has target bit x t + x c in Fin 2.
private lemma cnot_ket {w : ℕ} {c t : Fin w} (hc : c ≠ t) (x : Bits w) :
    (QGate.CNOT c t).mat.mulVec (ket x) = ket (Function.update x t (x t + x c)) := by
  funext y
  have col (U : Op w) : U.mulVec (ket x) y = U y x := by
    simp [Matrix.mulVec, dotProduct, ket, mul_ite]
  rw [col]
  have eq_input : y = x ↔ (∀ j, j ≠ t → y j = x j) ∧ y t = x t := by
    constructor
    · rintro rfl
      exact ⟨fun _ _ => rfl, rfl⟩
    · rintro ⟨away, bit⟩
      funext j
      by_cases h : j = t <;> simp [h, bit, away]
  have eq_output (d : Fin 2) :
      y = Function.update x t d ↔ (∀ j, j ≠ t → y j = x j) ∧ y t = d := by
    constructor
    · rintro rfl
      exact ⟨fun _ h => Function.update_of_ne h .., by simp⟩
    · rintro ⟨away, bit⟩
      funext j
      by_cases h : j = t <;> simp [h, bit, away]
  simp only [QGate.mat, Gate.mat, controlled, Matrix.of_apply, ite_eq_right hc,
    ket, eq_input, eq_output]
  by_cases away : ∀ j, j ≠ t → y j = x j
  · simp only [and_iff_right away, ite_eq_left away, away c hc]
    generalize x c = a
    generalize x t = b
    generalize y t = d
    fin_cases a <;> fin_cases b <;> fin_cases d <;> rfl
  · simp [away]



lemma runQ_append {w : ℕ} (l1 l2 : List (QGate w)) (ψ : Amp w) :
    runQ (l1 ++ l2) ψ = runQ l2 (runQ l1 ψ) := by
  simp [runQ, List.foldl_append]

lemma cx_run {w : ℕ} (c t : Fin w) (h : c ≠ t) (x : Bits w) :
    runQ [QGate.CNOT c t] (ket x) = ket (Function.update x t (x t + x c)) := by
  simp only [runQ, List.foldl_cons, List.foldl_nil]
  exact cnot_ket h x

lemma ccx_ket {w : ℕ} (a b dst : Fin w) (ha : a ≠ dst) (hb : b ≠ dst) (x : Bits w) :
    runQ [QGate.rnand ⟨a, b, dst, ha, hb⟩, QGate.rnand ⟨a, a, dst, ha, ha⟩,
      QGate.CNOT a dst] (ket x) = ket (Function.update x dst (x dst + x a * x b)) := by
  have ccx : ∀ d p q : Fin 2, d + (1 - p * q) + (1 - p * p) + p = d + p * q := by
    decide
  simp only [runQ, List.foldl_cons, List.foldl_nil, QGate.rnand_ket, cnot_ket ha]
  simp [Nand.toggle, Nand.value, ha, ccx]

def ccxG {w : ℕ} (a b d : Fin w) : List (QGate w) :=
  if h : a ≠ d ∧ b ≠ d then
    [QGate.rnand ⟨a, b, d, h.1, h.2⟩, QGate.rnand ⟨a, a, d, h.1, h.1⟩, QGate.CNOT a d]
  else []

lemma ccxG_run {w : ℕ} (a b d : Fin w) (ha : a ≠ d) (hb : b ≠ d) (x : Bits w) :
    runQ (ccxG a b d) (ket x) = ket (Function.update x d (x d + x a * x b)) := by
  rw [ccxG, dif_pos ⟨ha, hb⟩]
  exact ccx_ket a b d ha hb x

lemma ccxG_len {w : ℕ} (a b d : Fin w) : (ccxG a b d).length ≤ 3 := by
  unfold ccxG
  split <;> simp

/-! ## bits and carries -/

def bit (x k : ℕ) : Fin 2 := if x / 2 ^ k % 2 = 1 then 1 else 0

def carry (a b k : ℕ) : Fin 2 := if (a % 2 ^ k + b % 2 ^ k) / 2 ^ k = 1 then 1 else 0

lemma carry_zero (a b : ℕ) : carry a b 0 = 0 := by
  simp [carry, Nat.mod_one]

lemma carry_succ (a b k : ℕ) :
    carry a b (k + 1) = bit a k * bit b k + carry a b k * (bit a k + bit b k) := by
  have hP : 0 < 2 ^ k := by positivity
  have ha := Nat.mod_pow_succ (x := a) (b := 2) (k := k)
  have hb := Nat.mod_pow_succ (x := b) (b := 2) (k := k)
  have hp2 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  unfold carry bit
  rw [ha, hb, hp2]
  have hA := Nat.mod_lt a hP
  have hB := Nat.mod_lt b hP
  have hα : a / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hβ : b / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  generalize 2 ^ k = P at *
  generalize a % P = A at *
  generalize b % P = B at *
  generalize a / P % 2 = α at *
  generalize b / P % 2 = β at *
  have hdm := Nat.div_add_mod (A + B) P
  have hr := Nat.mod_lt (A + B) hP
  generalize (A + B) / P = c at *
  generalize (A + B) % P = r at *
  have hc : c < 2 := by
    by_contra hc
    have : P * 2 ≤ P * c := Nat.mul_le_mul_left P (by omega)
    omega
  interval_cases α <;> interval_cases β <;> interval_cases c <;>
    first
    | (rw [Nat.div_eq_of_lt_le (k := 0) (by omega) (by omega)]; decide)
    | (rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]; decide)

lemma mod_bit (x n k : ℕ) (hk : k < n) : x % 2 ^ n / 2 ^ k % 2 = x / 2 ^ k % 2 := by
  have hpow : 2 ^ n = 2 ^ k * (2 * 2 ^ (n - k - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have h := Nat.div_add_mod x (2 ^ n)
  have hP : 0 < 2 ^ k := by positivity
  conv_rhs => rw [← h]
  rw [hpow, show 2 ^ k * (2 * 2 ^ (n - k - 1)) * (x / (2 ^ k * (2 * 2 ^ (n - k - 1)))) +
      x % (2 ^ k * (2 * 2 ^ (n - k - 1))) = x % (2 ^ k * (2 * 2 ^ (n - k - 1))) +
      (2 * 2 ^ (n - k - 1) * (x / (2 ^ k * (2 * 2 ^ (n - k - 1))))) * 2 ^ k by ring]
  rw [Nat.add_mul_div_right _ _ hP, mul_assoc, Nat.add_mul_mod_self_left]

lemma sum_bit (a b n k : ℕ) (hk : k < n) :
    bit ((a + b) % 2 ^ n) k = bit a k + bit b k + carry a b k := by
  unfold bit carry
  rw [mod_bit _ _ _ hk]
  have hP : 0 < 2 ^ k := by positivity
  have ha := Nat.div_add_mod a (2 ^ k)
  have hb := Nat.div_add_mod b (2 ^ k)
  have hA := Nat.mod_lt a hP
  have hB := Nat.mod_lt b hP
  have hdm := Nat.div_add_mod (a % 2 ^ k + b % 2 ^ k) (2 ^ k)
  have hr := Nat.mod_lt (a % 2 ^ k + b % 2 ^ k) hP
  have key : (a + b) / 2 ^ k = a / 2 ^ k + b / 2 ^ k + (a % 2 ^ k + b % 2 ^ k) / 2 ^ k := by
    have : a + b = (a % 2 ^ k + b % 2 ^ k) % 2 ^ k +
        (a / 2 ^ k + b / 2 ^ k + (a % 2 ^ k + b % 2 ^ k) / 2 ^ k) * 2 ^ k := by
      linarith [ha, hb, hdm]
    rw [this, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt (Nat.mod_lt _ hP), zero_add]
  rw [key]
  have hc : (a % 2 ^ k + b % 2 ^ k) / 2 ^ k < 2 := by
    rw [Nat.div_lt_iff_lt_mul hP]; omega
  rw [Nat.add_mod, Nat.add_mod (a / 2 ^ k)]
  have hα : a / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hβ : b / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  generalize a / 2 ^ k % 2 = α at *
  generalize b / 2 ^ k % 2 = β at *
  generalize (a % 2 ^ k + b % 2 ^ k) / 2 ^ k = c at *
  interval_cases α <;> interval_cases β <;> interval_cases c <;> decide

end PEqualBQP.Outside.L_fnd_35

namespace PEqualBQP.Outside.L_fnd_35

/-! ## wires and register states -/

def W {n : ℕ} (hn : 0 < n) (k : ℕ) : Fin (3 * n) := ⟨k % (3 * n), Nat.mod_lt _ (by omega)⟩

def Aw {n : ℕ} (hn : 0 < n) (k : ℕ) : Fin (3 * n) := W hn k
def Bw {n : ℕ} (hn : 0 < n) (k : ℕ) : Fin (3 * n) := W hn (n + k)
def Cw {n : ℕ} (hn : 0 < n) (k : ℕ) : Fin (3 * n) := W hn (2 * n + k)

lemma W_val {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k < 3 * n) : (W hn k).val = k :=
  Nat.mod_eq_of_lt hk

lemma Aw_val {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k < n) : (Aw hn k).val = k :=
  W_val hn k (by omega)
lemma Bw_val {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k < n) : (Bw hn k).val = n + k :=
  W_val hn _ (by omega)
lemma Cw_val {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k < n) : (Cw hn k).val = 2 * n + k :=
  W_val hn _ (by omega)

def st (n : ℕ) (α β γ : ℕ → Fin 2) : Bits (3 * n) := fun i =>
  if i.val < n then α i.val else if i.val < 2 * n then β (i.val - n) else γ (i.val - 2 * n)

lemma st_A {n : ℕ} (hn : 0 < n) (α β γ : ℕ → Fin 2) (k : ℕ) (hk : k < n) :
    st n α β γ (Aw hn k) = α k := by
  simp only [st, Aw_val hn k hk, if_pos hk]

lemma st_B {n : ℕ} (hn : 0 < n) (α β γ : ℕ → Fin 2) (k : ℕ) (hk : k < n) :
    st n α β γ (Bw hn k) = β k := by
  simp only [st, Bw_val hn k hk]
  rw [if_neg (by omega), if_pos (by omega)]
  congr 1; omega

lemma st_C {n : ℕ} (hn : 0 < n) (α β γ : ℕ → Fin 2) (k : ℕ) (hk : k < n) :
    st n α β γ (Cw hn k) = γ k := by
  simp only [st, Cw_val hn k hk]
  rw [if_neg (by omega), if_neg (by omega)]
  congr 1; omega

lemma upd_B {n : ℕ} (hn : 0 < n) (α β γ : ℕ → Fin 2) (k : ℕ) (hk : k < n) (v : Fin 2) :
    Function.update (st n α β γ) (Bw hn k) v = st n α (Function.update β k v) γ := by
  funext i
  have hiff : i = Bw hn k ↔ i.val = n + k := by rw [Fin.ext_iff, Bw_val hn k hk]
  simp only [Function.update_apply, st, hiff]
  split_ifs <;> first | rfl | omega

lemma upd_C {n : ℕ} (hn : 0 < n) (α β γ : ℕ → Fin 2) (k : ℕ) (hk : k < n) (v : Fin 2) :
    Function.update (st n α β γ) (Cw hn k) v = st n α β (Function.update γ k v) := by
  funext i
  have hiff : i = Cw hn k ↔ i.val = 2 * n + k := by rw [Fin.ext_iff, Cw_val hn k hk]
  simp only [Function.update_apply, st, hiff]
  split_ifs <;> first | rfl | omega

lemma st_congr (n : ℕ) (α β γ α' β' γ' : ℕ → Fin 2) (ha : ∀ k < n, α k = α' k)
    (hb : ∀ k < n, β k = β' k) (hc : ∀ k < n, γ k = γ' k) : st n α β γ = st n α' β' γ' := by
  funext i
  have := i.isLt
  simp only [st]
  split_ifs with h1 h2
  · exact ha _ h1
  · exact hb _ (by omega)
  · exact hc _ (by omega)

lemma AB_ne {n : ℕ} (hn : 0 < n) (k l : ℕ) (hk : k < n) (hl : l < n) : Aw hn k ≠ Bw hn l := by
  intro e; have := congrArg Fin.val e; rw [Aw_val hn k hk, Bw_val hn l hl] at this; omega
lemma AC_ne {n : ℕ} (hn : 0 < n) (k l : ℕ) (hk : k < n) (hl : l < n) : Aw hn k ≠ Cw hn l := by
  intro e; have := congrArg Fin.val e; rw [Aw_val hn k hk, Cw_val hn l hl] at this; omega
lemma BC_ne {n : ℕ} (hn : 0 < n) (k l : ℕ) (hk : k < n) (hl : l < n) : Bw hn k ≠ Cw hn l := by
  intro e; have := congrArg Fin.val e; rw [Bw_val hn k hk, Cw_val hn l hl] at this; omega
lemma CB_ne {n : ℕ} (hn : 0 < n) (k l : ℕ) (hk : k < n) (hl : l < n) : Cw hn k ≠ Bw hn l := by
  intro e; have := congrArg Fin.val e; rw [Cw_val hn k hk, Bw_val hn l hl] at this; omega
lemma CC_ne {n : ℕ} (hn : 0 < n) (k l : ℕ) (hk : k < n) (hl : l < n) (h : k ≠ l) :
    Cw hn k ≠ Cw hn l := by
  intro e; have := congrArg Fin.val e; rw [Cw_val hn k hk, Cw_val hn l hl] at this; omega

/-! ## the circuit -/

def fwdStep {n : ℕ} (hn : 0 < n) (i : ℕ) : List (QGate (3 * n)) :=
  ccxG (Aw hn i) (Bw hn i) (Cw hn (i + 1)) ++ [QGate.CNOT (Aw hn i) (Bw hn i)] ++
    ccxG (Cw hn i) (Bw hn i) (Cw hn (i + 1))

def bwdStep {n : ℕ} (hn : 0 < n) (i : ℕ) : List (QGate (3 * n)) :=
  ccxG (Cw hn i) (Bw hn i) (Cw hn (i + 1)) ++ [QGate.CNOT (Aw hn i) (Bw hn i)] ++
    ccxG (Aw hn i) (Bw hn i) (Cw hn (i + 1)) ++
    [QGate.CNOT (Aw hn i) (Bw hn i), QGate.CNOT (Cw hn i) (Bw hn i)]

def fwdL {n : ℕ} (hn : 0 < n) : ℕ → List (QGate (3 * n))
  | 0 => []
  | j + 1 => fwdL hn j ++ fwdStep hn j

def bwdL {n : ℕ} (hn : 0 < n) : ℕ → List (QGate (3 * n))
  | 0 => []
  | j + 1 => bwdStep hn j ++ bwdL hn j

def topL {n : ℕ} (hn : 0 < n) : List (QGate (3 * n)) :=
  [QGate.CNOT (Aw hn (n - 1)) (Bw hn (n - 1)), QGate.CNOT (Cw hn (n - 1)) (Bw hn (n - 1))]

lemma fwdL_len {n : ℕ} (hn : 0 < n) (j : ℕ) : (fwdL hn j).length ≤ 7 * j := by
  induction j with
  | zero => simp [fwdL]
  | succ j ih =>
    simp only [fwdL, fwdStep, List.length_append, List.length_singleton]
    have := ccxG_len (Aw hn j) (Bw hn j) (Cw hn (j + 1))
    have := ccxG_len (Cw hn j) (Bw hn j) (Cw hn (j + 1))
    omega

lemma bwdL_len {n : ℕ} (hn : 0 < n) (j : ℕ) : (bwdL hn j).length ≤ 9 * j := by
  induction j with
  | zero => simp [bwdL]
  | succ j ih =>
    simp only [bwdL, bwdStep, List.length_append, List.length_singleton, List.length_cons,
      List.length_nil]
    have := ccxG_len (Aw hn j) (Bw hn j) (Cw hn (j + 1))
    have := ccxG_len (Cw hn j) (Bw hn j) (Cw hn (j + 1))
    omega

end PEqualBQP.Outside.L_fnd_35

namespace PEqualBQP.Outside.L_fnd_35

def Fs (n a b j : ℕ) : Bits (3 * n) :=
  st n (bit a) (fun k => if k < j then bit a k + bit b k else bit b k)
    (fun k => if k ≤ j then carry a b k else 0)

lemma fwd_step {n : ℕ} (hn : 0 < n) (a b j : ℕ) (hj : j + 1 < n) :
    runQ (fwdStep hn j) (ket (Fs n a b j)) = ket (Fs n a b (j + 1)) := by
  have h0 : j < n := by omega
  unfold fwdStep Fs
  rw [runQ_append, runQ_append, ccxG_run _ _ _ (AC_ne hn _ _ h0 hj) (BC_ne hn _ _ h0 hj),
    st_C hn _ _ _ _ hj, st_A hn _ _ _ _ h0, st_B hn _ _ _ _ h0, upd_C hn _ _ _ _ hj,
    cx_run _ _ (AB_ne hn _ _ h0 h0), st_B hn _ _ _ _ h0, st_A hn _ _ _ _ h0, upd_B hn _ _ _ _ h0,
    ccxG_run _ _ _ (CC_ne hn _ _ h0 hj (by omega)) (BC_ne hn _ _ h0 hj),
    st_C hn _ _ _ _ hj, st_C hn _ _ _ _ h0, st_B hn _ _ _ _ h0, upd_C hn _ _ _ _ hj]
  congr 1
  apply st_congr <;> intro k _
  · rfl
  · simp only [Function.update_apply]
    by_cases hkj : k = j
    · subst hkj
      simp only [if_true, lt_irrefl, if_false, show k < k + 1 by omega]
      generalize bit a k = p
      generalize bit b k = q
      revert p q
      decide
    · rw [if_neg hkj]
      by_cases hk : k < j
      · rw [if_pos hk, if_pos (by omega)]
      · rw [if_neg hk, if_neg (by omega)]
  · simp only [Function.update_apply]
    by_cases hkj : k = j + 1
    · subst hkj
      simp only [if_true, show j ≠ j + 1 by omega, if_false, le_refl, show ¬ j + 1 ≤ j by omega,
        lt_irrefl, carry_succ]
      generalize bit a j = p
      generalize bit b j = q
      generalize carry a b j = r
      revert p q r
      decide
    · rw [if_neg hkj, if_neg hkj]
      by_cases hk : k ≤ j
      · rw [if_pos hk, if_pos (by omega)]
      · rw [if_neg hk, if_neg (by omega)]

end PEqualBQP.Outside.L_fnd_35

namespace PEqualBQP.Outside.L_fnd_35

lemma runQ_cons {w : ℕ} (g : QGate w) (l : List (QGate w)) (ψ : Amp w) :
    runQ (g :: l) ψ = runQ l (runQ [g] ψ) := by
  simp [runQ]

def Bs (n a b j : ℕ) : Bits (3 * n) :=
  st n (bit a) (fun k => if j ≤ k then bit a k + bit b k + carry a b k else bit a k + bit b k)
    (fun k => if k ≤ j then carry a b k else 0)

lemma bwd_step {n : ℕ} (hn : 0 < n) (a b j : ℕ) (hj : j + 1 < n) :
    runQ (bwdStep hn j) (ket (Bs n a b (j + 1))) = ket (Bs n a b j) := by
  have h0 : j < n := by omega
  unfold bwdStep Bs
  rw [runQ_append, runQ_append, runQ_append,
    ccxG_run _ _ _ (CC_ne hn _ _ h0 hj (by omega)) (BC_ne hn _ _ h0 hj),
    st_C hn _ _ _ _ hj, st_C hn _ _ _ _ h0, st_B hn _ _ _ _ h0, upd_C hn _ _ _ _ hj,
    cx_run _ _ (AB_ne hn _ _ h0 h0), st_B hn _ _ _ _ h0, st_A hn _ _ _ _ h0, upd_B hn _ _ _ _ h0,
    ccxG_run _ _ _ (AC_ne hn _ _ h0 hj) (BC_ne hn _ _ h0 hj),
    st_C hn _ _ _ _ hj, st_A hn _ _ _ _ h0, st_B hn _ _ _ _ h0, upd_C hn _ _ _ _ hj,
    runQ_cons,
    cx_run _ _ (AB_ne hn _ _ h0 h0), st_B hn _ _ _ _ h0, st_A hn _ _ _ _ h0, upd_B hn _ _ _ _ h0,
    cx_run _ _ (CB_ne hn _ _ h0 h0), st_B hn _ _ _ _ h0, st_C hn _ _ _ _ h0, upd_B hn _ _ _ _ h0]
  congr 1
  apply st_congr <;> intro k _
  · rfl
  · simp only [Function.update_apply]
    by_cases hkj : k = j
    · subst hkj
      simp only [if_true, le_refl, show ¬ k + 1 ≤ k by omega, if_false, show k ≠ k + 1 by omega, show k ≤ k + 1 by omega]
      generalize bit a k = p
      generalize bit b k = q
      generalize carry a b k = r
      revert p q r
      decide
    · rw [if_neg hkj, if_neg hkj, if_neg hkj]
      by_cases hk : j + 1 ≤ k
      · rw [if_pos hk, if_pos (by omega)]
      · rw [if_neg hk, if_neg (by omega)]
  · simp only [Function.update_apply]
    by_cases hkj : k = j + 1
    · subst hkj
      simp only [if_true, le_refl, show ¬ j + 1 ≤ j by omega, if_false, show j ≤ j + 1 by omega,
        carry_succ]
      generalize bit a j = p
      generalize bit b j = q
      generalize carry a b j = r
      revert p q r
      decide
    · rw [if_neg hkj, if_neg hkj]
      by_cases hk : k ≤ j
      · rw [if_pos hk, if_pos (by omega)]
      · rw [if_neg hk, if_neg (by omega)]

end PEqualBQP.Outside.L_fnd_35

namespace PEqualBQP.Outside.L_fnd_35

lemma fwd_all {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    ∀ j, j ≤ n - 1 → runQ (fwdL hn j) (ket (Fs n a b 0)) = ket (Fs n a b j) := by
  intro j
  induction j with
  | zero => intro _; simp [fwdL, runQ]
  | succ j ih =>
    intro hj
    rw [fwdL, runQ_append, ih (by omega), fwd_step hn a b j (by omega)]

lemma bwd_all {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    ∀ j, j ≤ n - 1 → runQ (bwdL hn j) (ket (Bs n a b j)) = ket (Bs n a b 0) := by
  intro j
  induction j with
  | zero => intro _; simp [bwdL, runQ]
  | succ j ih =>
    intro hj
    rw [bwdL, runQ_append, bwd_step hn a b j (by omega), ih (by omega)]

lemma top_step {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    runQ (topL hn) (ket (Fs n a b (n - 1))) = ket (Bs n a b (n - 1)) := by
  have h0 : n - 1 < n := by omega
  unfold topL Fs Bs
  rw [runQ_cons,
    cx_run _ _ (AB_ne hn _ _ h0 h0), st_B hn _ _ _ _ h0, st_A hn _ _ _ _ h0, upd_B hn _ _ _ _ h0,
    cx_run _ _ (CB_ne hn _ _ h0 h0), st_B hn _ _ _ _ h0, st_C hn _ _ _ _ h0, upd_B hn _ _ _ _ h0]
  congr 1
  apply st_congr <;> intro k hk
  · rfl
  · simp only [Function.update_apply]
    by_cases hkj : k = n - 1
    · subst hkj
      simp only [if_true, lt_irrefl, if_false, le_refl]
      generalize bit a (n - 1) = p
      generalize bit b (n - 1) = q
      generalize carry a b (n - 1) = r
      revert p q r
      decide
    · rw [if_neg hkj, if_neg hkj, if_pos (by omega), if_neg (by omega)]
  · rfl

lemma init_eq (n a b : ℕ) :
    (fun i : Fin (3 * n) => if i.val < n then (if a / 2 ^ i.val % 2 = 1 then (1 : Fin 2) else 0)
      else if i.val < 2 * n then (if b / 2 ^ (i.val - n) % 2 = 1 then 1 else 0) else 0) =
      Fs n a b 0 := by
  have hb : (fun k => if k < 0 then bit a k + bit b k else bit b k) = bit b := by
    funext k; simp
  have hc : (fun k => if k ≤ 0 then carry a b k else 0) = fun _ => 0 := by
    funext k
    split_ifs with h
    · rw [Nat.le_zero.1 h, carry_zero]
    · rfl
  unfold Fs
  rw [hb, hc]
  rfl

lemma final_eq (n a b : ℕ) :
    Bs n a b 0 = (fun i : Fin (3 * n) => if i.val < n then
      (if a / 2 ^ i.val % 2 = 1 then (1 : Fin 2) else 0)
      else if i.val < 2 * n then (if ((a + b) % 2 ^ n) / 2 ^ (i.val - n) % 2 = 1 then 1 else 0)
      else 0) := by
  have htgt : (fun i : Fin (3 * n) => if i.val < n then
      (if a / 2 ^ i.val % 2 = 1 then (1 : Fin 2) else 0)
      else if i.val < 2 * n then (if ((a + b) % 2 ^ n) / 2 ^ (i.val - n) % 2 = 1 then 1 else 0)
      else 0) = st n (bit a) (bit ((a + b) % 2 ^ n)) (fun _ => 0) := rfl
  rw [htgt]
  unfold Bs
  apply st_congr <;> intro k hk
  · rfl
  · simp only [Nat.zero_le, if_true]
    exact (sum_bit a b n k hk).symm
  · split_ifs with h
    · rw [Nat.le_zero.1 h, carry_zero]
    · rfl

end PEqualBQP.Outside.L_fnd_35

theorem PEqualBQP.Outside.L_fnd_35 : ∀ n : ℕ, 1 ≤ n → ∃ gs : List (PEqualBQP.UniformLanguages.QGate (3 * n)), gs.length ≤ 20 * n ∧ ∀ a b : ℕ, a < 2 ^ n → b < 2 ^ n → PEqualBQP.UniformLanguages.runQ gs (PEqualBQP.ket (fun i : Fin (3 * n) => if i.val < n then (if a / 2 ^ i.val % 2 = 1 then 1 else 0) else if i.val < 2 * n then (if b / 2 ^ (i.val - n) % 2 = 1 then 1 else 0) else 0)) = PEqualBQP.ket (fun i : Fin (3 * n) => if i.val < n then (if a / 2 ^ i.val % 2 = 1 then 1 else 0) else if i.val < 2 * n then (if ((a + b) % 2 ^ n) / 2 ^ (i.val - n) % 2 = 1 then 1 else 0) else 0) := by
  intro n hn
  have hn0 : 0 < n := hn
  refine ⟨PEqualBQP.Outside.L_fnd_35.fwdL hn0 (n - 1) ++ PEqualBQP.Outside.L_fnd_35.topL hn0 ++
    PEqualBQP.Outside.L_fnd_35.bwdL hn0 (n - 1), ?_, ?_⟩
  · have h1 := PEqualBQP.Outside.L_fnd_35.fwdL_len hn0 (n - 1)
    have h2 := PEqualBQP.Outside.L_fnd_35.bwdL_len hn0 (n - 1)
    simp only [List.length_append, PEqualBQP.Outside.L_fnd_35.topL, List.length_cons,
      List.length_nil]
    omega
  · intro a b _ _
    rw [PEqualBQP.Outside.L_fnd_35.init_eq, PEqualBQP.Outside.L_fnd_35.runQ_append,
      PEqualBQP.Outside.L_fnd_35.runQ_append,
      PEqualBQP.Outside.L_fnd_35.fwd_all hn0 a b (n - 1) le_rfl,
      PEqualBQP.Outside.L_fnd_35.top_step, PEqualBQP.Outside.L_fnd_35.bwd_all hn0 a b (n - 1) le_rfl,
      PEqualBQP.Outside.L_fnd_35.final_eq]
