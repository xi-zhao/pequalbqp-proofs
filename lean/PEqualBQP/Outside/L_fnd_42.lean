import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_fnd_42
open PEqualBQP

lemma sum_bits_eq_update {n : ℕ} (q : Fin n) (x : Bits n) (f : Bits n → ℂ)
    (hf : ∀ z, (¬ ∀ j, j ≠ q → z j = x j) → f z = 0) :
    ∑ z : Bits n, f z = f (Function.update x q 0) + f (Function.update x q 1) := by
  have hne : Function.update x q 0 ≠ Function.update x q 1 := by
    intro h
    have hq := congrFun h q
    simp at hq
  rw [← Finset.sum_subset (Finset.subset_univ
    ({Function.update x q 0, Function.update x q 1} : Finset (Bits n)))]
  · exact Finset.sum_pair hne
  · intro z _ hz
    apply hf
    intro hall
    apply hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    generalize hzq : z q = a
    fin_cases a
    · left
      funext j
      by_cases hj : j = q
      · subst hj; simpa using hzq
      · rw [Function.update_of_ne hj]; exact hall j hj
    · right
      funext j
      by_cases hj : j = q
      · subst hj; simpa using hzq
      · rw [Function.update_of_ne hj]; exact hall j hj

lemma onQubit_mulVec {n : ℕ} (q : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Amp n) (x : Bits n) :
    Matrix.mulVec (onQubit q g) v x =
      g (x q) 0 * v (Function.update x q 0) + g (x q) 1 * v (Function.update x q 1) := by
  rw [Matrix.mulVec, dotProduct, sum_bits_eq_update q x]
  · have h0 : ∀ j, j ≠ q → x j = Function.update x q 0 j :=
      fun j hj => (Function.update_of_ne hj _ _).symm
    have h1 : ∀ j, j ≠ q → x j = Function.update x q 1 j :=
      fun j hj => (Function.update_of_ne hj _ _).symm
    simp only [onQubit, Matrix.of_apply, Function.update_self, ite_eq_left h0, ite_eq_left h1]
  · intro z hz
    have hxz : ¬ ∀ j, j ≠ q → x j = z j := fun h => hz (fun j hj => (h j hj).symm)
    simp [onQubit, hxz]

lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

lemma Z_mulVec {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.Z q).mat.mulVec v x = if x q = 0 then v x else - v x := by
  change Matrix.mulVec (onQubit q matZ) v x = _
  rw [onQubit_mulVec]
  rcases fin2_cases (x q) with h | h
  · have e : Function.update x q 0 = x := by rw [← h]; exact Function.update_eq_self q x
    rw [h, e]; simp [matZ]
  · have e : Function.update x q 1 = x := by rw [← h]; exact Function.update_eq_self q x
    rw [h, e]; simp [matZ]

lemma X_mulVec {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.X q).mat.mulVec v x =
      if x q = 0 then v (Function.update x q 1) else v (Function.update x q 0) := by
  change Matrix.mulVec (onQubit q matX) v x = _
  rw [onQubit_mulVec]
  rcases fin2_cases (x q) with h | h
  · rw [h]; simp [matX]
  · rw [h]; simp [matX]

lemma CNOT_mulVec {n : ℕ} (c t : Fin n) (hct : c ≠ t) (v : Amp n) (x : Bits n) :
    (Gate.CNOT c t).mat.mulVec v x =
      if x c = 0 then v x else (Gate.X t).mat.mulVec v x := by
  by_cases h : x c = 0
  · rw [if_pos h]
    simp only [Gate.mat, controlled, Matrix.mulVec, dotProduct, Matrix.of_apply, if_neg hct, if_pos h]
    simp
  · rw [if_neg h]
    simp only [Gate.mat, controlled, Matrix.mulVec, dotProduct, Matrix.of_apply, if_neg hct, if_neg h,
      onQubit]

noncomputable def c : ℂ := 1 / (Real.sqrt 2 : ℂ)

lemma H_mulVec {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.H q).mat.mulVec v x =
      if x q = 0 then c * v (Function.update x q 0) + c * v (Function.update x q 1)
      else c * v (Function.update x q 0) - c * v (Function.update x q 1) := by
  change Matrix.mulVec (onQubit q matH) v x = _
  rw [onQubit_mulVec]
  rcases fin2_cases (x q) with h | h
  · rw [h]; simp [matH, c]
  · rw [h]; simp [matH, c]; ring


def flipIf {n : ℕ} (c t : Fin n) (x : Bits n) : Bits n :=
  if x c = 1 then Function.update x t (x t + 1) else x

lemma CNOT_mv {n : ℕ} (c t : Fin n) (hct : c ≠ t) (v : Amp n) (x : Bits n) :
    (Gate.CNOT c t).mat.mulVec v x = v (flipIf c t x) := by
  rw [CNOT_mulVec c t hct, X_mulVec]
  unfold flipIf
  rcases fin2_cases (x c) with h | h <;> rcases fin2_cases (x t) with h' | h' <;> simp [h, h']

lemma T_mv {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.T q).mat.mulVec v x = (if x q = 1 then omega else 1) * v x := by
  change Matrix.mulVec (onQubit q matT) v x = _
  rw [onQubit_mulVec]
  rcases fin2_cases (x q) with h | h
  · have e : Function.update x q 0 = x := by rw [← h]; exact Function.update_eq_self q x
    rw [h, e]; simp [matT]
  · have e : Function.update x q 1 = x := by rw [← h]; exact Function.update_eq_self q x
    rw [h, e]; simp [matT]

lemma Tdg_mv {n : ℕ} (q : Fin n) (v : Amp n) (x : Bits n) :
    (Gate.Tdg q).mat.mulVec v x = (if x q = 1 then star omega else 1) * v x := by
  change Matrix.mulVec (onQubit q matTdg) v x = _
  rw [onQubit_mulVec]
  rcases fin2_cases (x q) with h | h
  · have e : Function.update x q 0 = x := by rw [← h]; exact Function.update_eq_self q x
    rw [h, e]; simp [matTdg]
  · have e : Function.update x q 1 = x := by rw [← h]; exact Function.update_eq_self q x
    rw [h, e]; simp [matTdg]

lemma sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma omega_sq : omega ^ 2 = Complex.I := by
  rw [omega, div_pow, sqrt2_sq, add_sq, Complex.I_sq]
  ring

lemma omega_four : omega ^ 4 = -1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, omega_sq, Complex.I_sq]

lemma omega_eight : omega ^ 8 = 1 := by
  rw [show 8 = 4 * 2 from rfl, pow_mul, omega_four]
  norm_num

lemma star_omega : star omega = omega ^ 7 := by
  have h7 : omega ^ 7 = -(Complex.I * omega) := by
    rw [show 7 = 4 + 2 + 1 from rfl, pow_add, pow_add, omega_four, omega_sq, pow_one]
    ring
  rw [h7, omega, Complex.star_def, map_div₀, Complex.conj_ofReal, map_add, map_one,
    Complex.conj_I, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination ((Real.sqrt 2 : ℂ))⁻¹ * Complex.I_sq

lemma omega_pow_mod (k : ℕ) : omega ^ k = omega ^ (k % 8) := by
  conv_lhs => rw [← Nat.div_add_mod k 8, pow_add, pow_mul, omega_eight, one_pow, one_mul]

def cczC : Circuit 5 :=
  [Gate.T 0, Gate.T 1, Gate.T 2, Gate.CNOT 0 1, Gate.Tdg 1, Gate.CNOT 1 2, Gate.T 2,
    Gate.CNOT 0 2, Gate.Tdg 2, Gate.CNOT 0 1, Gate.CNOT 1 2, Gate.CNOT 0 2, Gate.Tdg 2,
    Gate.CNOT 0 2]

lemma ccz_perm (x : Bits 5) :
    flipIf 0 1 (flipIf 1 2 (flipIf 0 2 (flipIf 0 1 (flipIf 1 2 (flipIf 0 2 (flipIf 0 2 x)))))) = x := by
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    rcases fin2_cases (x 2) with h2 | h2 <;>
  · funext j
    fin_cases j <;> simp (config := { decide := true }) [flipIf, Function.update_apply, h0, h1, h2]

lemma ccz_mv (v : Amp 5) (x : Bits 5) :
    (Circuit.mat cczC).mulVec v x = (if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 then -1 else 1) * v x := by
  simp only [Circuit.mat, cczC, List.foldl_cons, List.foldl_nil, mul_one, ← Matrix.mulVec_mulVec,
    T_mv, Tdg_mv, CNOT_mv _ _ (by decide : (0 : Fin 5) ≠ 1), CNOT_mv _ _ (by decide : (0 : Fin 5) ≠ 2),
    CNOT_mv _ _ (by decide : (1 : Fin 5) ≠ 2), ccz_perm]
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    rcases fin2_cases (x 2) with h2 | h2 <;>
  · simp (config := { decide := true }) [flipIf, Function.update_apply, star_omega, h0, h1, h2] <;>
    ring_nf <;>
    first
    | rfl
    | (rw [omega_pow_mod]; norm_num [omega_four])

lemma foldl_mat {n : ℕ} (C : Circuit n) (U : Op n) :
    C.foldl (fun U g => g.mat * U) U = C.mat * U := by
  induction C generalizing U with
  | nil => simp [Circuit.mat]
  | cons g C ih =>
    simp only [Circuit.mat, List.foldl_cons] at ih ⊢
    rw [ih, ih (g.mat * 1), mul_one, Matrix.mul_assoc]

lemma mat_append {n : ℕ} (A B : Circuit n) : Circuit.mat (A ++ B) = B.mat * A.mat := by
  unfold Circuit.mat
  rw [List.foldl_append, foldl_mat]
  rfl

lemma mat_single {n : ℕ} (g : Gate n) : Circuit.mat [g] = g.mat := by
  simp [Circuit.mat]

def tof (x : Bits 5) : Bits 5 := if x 1 = 1 ∧ x 2 = 1 then Function.update x 0 (x 0 + 1) else x

lemma cc_half : c * c = 1 / 2 := by
  unfold c
  rw [div_mul_div_comm, one_mul, ← sq, sqrt2_sq]

lemma c_sq : c ^ 2 = 1 / 2 := by
  rw [sq, cc_half]

lemma tof_mv (v : Amp 5) (x : Bits 5) :
    (Circuit.mat ([Gate.H 0] ++ cczC ++ [Gate.H 0])).mulVec v x = v (tof x) := by
  rw [mat_append, mat_append, mat_single, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [H_mulVec, ccz_mv, ccz_mv, H_mulVec, H_mulVec]
  simp only [Function.update_idem, Function.update_self, Function.update_apply]
  have e0 : ∀ b : Fin 2, x 0 = b → Function.update x 0 b = x := by
    intro b hb; rw [← hb]; exact Function.update_eq_self 0 x
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    rcases fin2_cases (x 2) with h2 | h2 <;>
  · simp [tof, h0, h1, h2, e0 _ h0]
    ring_nf
    rw [c_sq]
    ring

def preC : Circuit 5 := [Gate.CNOT 0 1, Gate.CNOT 0 2]
def postC : Circuit 5 := [Gate.CNOT 1 3, Gate.CNOT 1 4, Gate.CNOT 2 4, Gate.CNOT 3 1, Gate.CNOT 3 2,
  Gate.CNOT 4 2, Gate.CNOT 0 1, Gate.CNOT 0 2]
def Rbit : Circuit 5 := preC ++ ([Gate.H 0] ++ cczC ++ [Gate.H 0]) ++ postC

def piPre (x : Bits 5) : Bits 5 := flipIf 0 1 (flipIf 0 2 x)
def piPost (x : Bits 5) : Bits 5 :=
  flipIf 1 3 (flipIf 1 4 (flipIf 2 4 (flipIf 3 1 (flipIf 3 2 (flipIf 4 2 (flipIf 0 1 (flipIf 0 2 x)))))))

lemma Rbit_mv (v : Amp 5) (x : Bits 5) :
    (Circuit.mat Rbit).mulVec v x = v (piPre (tof (piPost x))) := by
  rw [Rbit, mat_append, mat_append, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [postC, Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one, ← Matrix.mulVec_mulVec,
    CNOT_mv _ _ (by decide : (1 : Fin 5) ≠ 3), CNOT_mv _ _ (by decide : (1 : Fin 5) ≠ 4),
    CNOT_mv _ _ (by decide : (2 : Fin 5) ≠ 4), CNOT_mv _ _ (by decide : (3 : Fin 5) ≠ 1),
    CNOT_mv _ _ (by decide : (3 : Fin 5) ≠ 2), CNOT_mv _ _ (by decide : (4 : Fin 5) ≠ 2),
    CNOT_mv _ _ (by decide : (0 : Fin 5) ≠ 1), CNOT_mv _ _ (by decide : (0 : Fin 5) ≠ 2)]
  rw [← Circuit.mat, tof_mv]
  simp only [preC, Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one, ← Matrix.mulVec_mulVec,
    CNOT_mv _ _ (by decide : (0 : Fin 5) ≠ 1), CNOT_mv _ _ (by decide : (0 : Fin 5) ≠ 2)]
  rfl

@[simp] lemma ca0 : Fin.castAdd 2 (0 : Fin 3) = (0 : Fin 5) := rfl
@[simp] lemma ca1 : Fin.castAdd 2 (1 : Fin 3) = (1 : Fin 5) := rfl
@[simp] lemma ca2 : Fin.castAdd 2 (2 : Fin 3) = (2 : Fin 5) := rfl
@[simp] lemma na0 : Fin.natAdd 3 (0 : Fin 2) = (3 : Fin 5) := rfl
@[simp] lemma na1 : Fin.natAdd 3 (1 : Fin 2) = (4 : Fin 5) := rfl

lemma bits3_zero (x : Bits 3) : x = 0 ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2⟩
    funext i; fin_cases i <;> assumption

lemma bits3_one (x : Bits 3) : x = (fun _ => 1) ↔ x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2⟩
    funext i; fin_cases i <;> assumption

lemma bits2_zero (x : Bits 2) : x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1⟩
    funext i; fin_cases i <;> assumption

def liftF : Amp 3 → Amp 2 → Amp 5 := fun v s x => v (fun i => x (Fin.castAdd 2 i)) * s (fun j => x (Fin.natAdd 3 j))
def synF : ℂ → ℂ → ℂ → ℂ → Amp 2 := fun cI c0 c1 c2 s => if s 0 = 0 then (if s 1 = 0 then cI else c2) else (if s 1 = 0 then c0 else c1)
def bcF : ℂ → ℂ → Amp 3 := fun α β x => if x = 0 then α else if x = (fun _ => 1) then β else 0

lemma errX (cI c0 c1 c2 : ℂ) (w : Amp 3) (d : Bits 3) :
    (cI • (1 : Op 3) + c0 • (Gate.X 0).mat + c1 • (Gate.X 1).mat + c2 • (Gate.X 2).mat).mulVec w d =
      cI * w d + c0 * (Gate.X 0).mat.mulVec w d + c1 * (Gate.X 1).mat.mulVec w d +
        c2 * (Gate.X 2).mat.mulVec w d := by
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]

lemma partA (α β cI c0 c1 c2 : ℂ) :
    (Circuit.mat Rbit).mulVec (liftF ((cI • (1 : Op 3) + c0 • (Gate.X 0).mat + c1 • (Gate.X 1).mat +
      c2 • (Gate.X 2).mat).mulVec (bcF α β)) (ket0 2)) = liftF (bcF α β) (synF cI c0 c1 c2) := by
  funext x
  rw [Rbit_mv]
  simp only [liftF, errX, X_mulVec]
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    rcases fin2_cases (x 2) with h2 | h2 <;> rcases fin2_cases (x 3) with h3 | h3 <;>
    rcases fin2_cases (x 4) with h4 | h4 <;>
    simp (config := { decide := true }) [bcF, synF, ket0, bits3_zero, bits3_one, bits2_zero, piPre, piPost,
      tof, flipIf, Function.update_apply, h0, h1, h2, h3, h4] <;> ring

lemma c6 : c ^ 6 = 1 / 8 := by
  have : c ^ 6 = (c ^ 2) ^ 3 := by ring
  rw [this, c_sq]; norm_num

lemma oq_comm {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (g h : Matrix (Fin 2) (Fin 2) ℂ) (v : Amp n) :
    (onQubit p g).mulVec ((onQubit q h).mulVec v) = (onQubit q h).mulVec ((onQubit p g).mulVec v) := by
  funext x
  simp only [onQubit_mulVec, Function.update_of_ne hpq, Function.update_of_ne hpq.symm]
  rw [Function.update_comm hpq 0 0, Function.update_comm hpq 0 1, Function.update_comm hpq 1 0,
    Function.update_comm hpq 1 1]
  ring

lemma pass2 {n : ℕ} (a b q : Fin n) (ha : q ≠ a) (hb : q ≠ b) (g h1 h2 : Matrix (Fin 2) (Fin 2) ℂ) (v : Amp n) :
    (onQubit q g).mulVec ((onQubit a h1).mulVec ((onQubit b h2).mulVec v)) =
      (onQubit a h1).mulVec ((onQubit b h2).mulVec ((onQubit q g).mulVec v)) := by
  rw [oq_comm q a ha, oq_comm q b hb]

lemma HH1 {n : ℕ} (q : Fin n) (v : Amp n) :
    (onQubit q matH).mulVec ((onQubit q matH).mulVec v) = v := by
  funext x
  have e := H_mulVec q
  simp only [Gate.mat] at e
  simp only [e, Function.update_idem, Function.update_self]
  rcases fin2_cases (x q) with h | h
  · have ex : Function.update x q 0 = x := by rw [← h]; exact Function.update_eq_self q x
    simp [h, ex]; ring_nf; rw [c_sq]; ring
  · have ex : Function.update x q 1 = x := by rw [← h]; exact Function.update_eq_self q x
    simp [h, ex]; ring_nf; rw [c_sq]; ring

lemma HZH1 {n : ℕ} (q : Fin n) (v : Amp n) :
    (onQubit q matH).mulVec ((onQubit q matZ).mulVec ((onQubit q matH).mulVec v)) =
      (onQubit q matX).mulVec v := by
  funext x
  have e := H_mulVec q
  have ez := Z_mulVec q
  have ex := X_mulVec q
  simp only [Gate.mat] at e ez ex
  simp only [e, ez, ex, Function.update_idem, Function.update_self]
  rcases fin2_cases (x q) with h | h
  · simp [h]; ring_nf; rw [c_sq]; ring
  · simp [h]; ring_nf; rw [c_sq]; ring

lemma sandwich {n : ℕ} (a b q : Fin n) (ha : q ≠ a) (hb : q ≠ b) (hab : b ≠ a) (w : Amp n) :
    (onQubit a matH).mulVec ((onQubit b matH).mulVec ((onQubit q matH).mulVec ((onQubit q matZ).mulVec
      ((onQubit a matH).mulVec ((onQubit b matH).mulVec ((onQubit q matH).mulVec w)))))) =
      (onQubit q matX).mulVec w := by
  rw [pass2 a b q ha hb matZ, pass2 a b q ha hb matH, HZH1, oq_comm b a hab, HH1, HH1]

lemma KK {n : ℕ} (a b : Fin n) (hab : b ≠ a) (w : Amp n) :
    (onQubit a matH).mulVec ((onQubit b matH).mulVec ((onQubit a matH).mulVec ((onQubit b matH).mulVec w))) = w := by
  rw [oq_comm b a hab, HH1, HH1]

noncomputable def Hs3 : Op 3 := Circuit.mat [Gate.H 0, Gate.H 1, Gate.H 2]

lemma Hs3_q0 (w : Amp 3) : Hs3.mulVec w =
    (onQubit 1 matH).mulVec ((onQubit 2 matH).mulVec ((onQubit 0 matH).mulVec w)) := by
  simp only [Hs3, Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one, ← Matrix.mulVec_mulVec, Gate.mat]
  rw [oq_comm 2 1 (by decide)]

lemma Hs3_q1 (w : Amp 3) : Hs3.mulVec w =
    (onQubit 2 matH).mulVec ((onQubit 0 matH).mulVec ((onQubit 1 matH).mulVec w)) := by
  simp only [Hs3, Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one, ← Matrix.mulVec_mulVec, Gate.mat]
  rw [oq_comm 1 0 (by decide)]

lemma Hs3_q2 (w : Amp 3) : Hs3.mulVec w =
    (onQubit 0 matH).mulVec ((onQubit 1 matH).mulVec ((onQubit 2 matH).mulVec w)) := by
  simp only [Hs3, Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one, ← Matrix.mulVec_mulVec, Gate.mat]
  rw [oq_comm 2 1 (by decide), oq_comm 2 0 (by decide), oq_comm 1 0 (by decide)]

lemma HZH (q : Fin 3) (w : Amp 3) : Hs3.mulVec ((Gate.Z q).mat.mulVec (Hs3.mulVec w)) = (Gate.X q).mat.mulVec w := by
  simp only [Gate.mat]
  fin_cases q
  · rw [Hs3_q0, Hs3_q0]; exact sandwich 1 2 0 (by decide) (by decide) (by decide) w
  · rw [Hs3_q1, Hs3_q1]; exact sandwich 2 0 1 (by decide) (by decide) (by decide) w
  · rw [Hs3_q2, Hs3_q2]; exact sandwich 0 1 2 (by decide) (by decide) (by decide) w

lemma HH (w : Amp 3) : Hs3.mulVec (Hs3.mulVec w) = w := by
  rw [Hs3_q0, Hs3_q0, pass2 1 2 0 (by decide) (by decide) matH, HH1]
  exact KK 1 2 (by decide) w

lemma data_upd (x : Bits 5) (q : Fin 3) (b : Fin 2) :
    (fun i : Fin 3 => Function.update x (Fin.castAdd 2 q) b (Fin.castAdd 2 i)) =
      Function.update (fun i : Fin 3 => x (Fin.castAdd 2 i)) q b := by
  funext i
  by_cases h : i = q
  · subst h; simp
  · have h' : Fin.castAdd 2 i ≠ Fin.castAdd 2 q := fun e => h (Fin.castAdd_injective 3 2 e)
    rw [Function.update_of_ne h', Function.update_of_ne h]

lemma anc_upd (x : Bits 5) (q : Fin 3) (b : Fin 2) :
    (fun j : Fin 2 => Function.update x (Fin.castAdd 2 q) b (Fin.natAdd 3 j)) =
      (fun j : Fin 2 => x (Fin.natAdd 3 j)) := by
  funext j
  have h' : Fin.natAdd 3 j ≠ Fin.castAdd 2 q := by
    intro e
    have := congrArg Fin.val e
    simp at this
    omega
  rw [Function.update_of_ne h']

lemma lift_oq (q : Fin 3) (g : Matrix (Fin 2) (Fin 2) ℂ) (w : Amp 3) (s : Amp 2) :
    (onQubit (Fin.castAdd 2 q) g).mulVec (liftF w s) = liftF ((onQubit q g).mulVec w) s := by
  funext x
  simp only [liftF, onQubit_mulVec, data_upd, anc_upd]
  ring

noncomputable def Hs5 : Op 5 := Circuit.mat [Gate.H 0, Gate.H 1, Gate.H 2]

lemma lift_Hs (w : Amp 3) (s : Amp 2) : Hs5.mulVec (liftF w s) = liftF (Hs3.mulVec w) s := by
  simp only [Hs5, Hs3, Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one, ← Matrix.mulVec_mulVec, Gate.mat]
  rw [show (0 : Fin 5) = Fin.castAdd 2 (0 : Fin 3) from rfl, show (1 : Fin 5) = Fin.castAdd 2 (1 : Fin 3) from rfl,
    show (2 : Fin 5) = Fin.castAdd 2 (2 : Fin 3) from rfl, lift_oq, lift_oq, lift_oq]

lemma conj_err (cI c0 c1 c2 : ℂ) (w : Amp 3) :
    Hs3.mulVec ((cI • (1 : Op 3) + c0 • (Gate.Z 0).mat + c1 • (Gate.Z 1).mat + c2 • (Gate.Z 2).mat).mulVec
      (Hs3.mulVec w)) =
      (cI • (1 : Op 3) + c0 • (Gate.X 0).mat + c1 • (Gate.X 1).mat + c2 • (Gate.X 2).mat).mulVec w := by
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.one_mulVec,
    HZH, HH]

def H5C : Circuit 5 := [Gate.H 0, Gate.H 1, Gate.H 2]
def Rph : Circuit 5 := H5C ++ Rbit ++ H5C

lemma partB (α β cI c0 c1 c2 : ℂ) :
    (Circuit.mat Rph).mulVec (liftF ((cI • (1 : Op 3) + c0 • (Gate.Z 0).mat + c1 • (Gate.Z 1).mat +
      c2 • (Gate.Z 2).mat).mulVec (Hs3.mulVec (bcF α β))) (ket0 2)) =
      liftF (Hs3.mulVec (bcF α β)) (synF cI c0 c1 c2) := by
  rw [Rph, mat_append, mat_append, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h5 : Circuit.mat H5C = Hs5 := rfl
  rw [h5, lift_Hs, conj_err, partA, lift_Hs]

end PEqualBQP.Outside.L_fnd_42

open PEqualBQP PEqualBQP.Outside.L_fnd_42

theorem PEqualBQP.Outside.L_fnd_42 : let lift : PEqualBQP.Amp 3 → PEqualBQP.Amp 2 → PEqualBQP.Amp 5 := fun v s x => v (fun i => x (Fin.castAdd 2 i)) * s (fun j => x (Fin.natAdd 3 j)); let syn : ℂ → ℂ → ℂ → ℂ → PEqualBQP.Amp 2 := fun cI c0 c1 c2 s => if s 0 = 0 then (if s 1 = 0 then cI else c2) else (if s 1 = 0 then c0 else c1); let bitCode : ℂ → ℂ → PEqualBQP.Amp 3 := fun α β x => if x = 0 then α else if x = (fun _ => 1) then β else 0; let phaseCode : ℂ → ℂ → PEqualBQP.Amp 3 := fun α β => (PEqualBQP.Circuit.mat [PEqualBQP.Gate.H 0, PEqualBQP.Gate.H 1, PEqualBQP.Gate.H 2]).mulVec (bitCode α β); (∃ R : PEqualBQP.Circuit 5, ∀ (α β cI c0 c1 c2 : ℂ), R.mat.mulVec (lift ((cI • (1 : PEqualBQP.Op 3) + c0 • (PEqualBQP.Gate.X 0).mat + c1 • (PEqualBQP.Gate.X 1).mat + c2 • (PEqualBQP.Gate.X 2).mat).mulVec (bitCode α β)) (PEqualBQP.ket0 2)) = lift (bitCode α β) (syn cI c0 c1 c2)) ∧ (∃ R : PEqualBQP.Circuit 5, ∀ (α β cI c0 c1 c2 : ℂ), R.mat.mulVec (lift ((cI • (1 : PEqualBQP.Op 3) + c0 • (PEqualBQP.Gate.Z 0).mat + c1 • (PEqualBQP.Gate.Z 1).mat + c2 • (PEqualBQP.Gate.Z 2).mat).mulVec (phaseCode α β)) (PEqualBQP.ket0 2)) = lift (phaseCode α β) (syn cI c0 c1 c2)) := by
  intro lift syn bitCode phaseCode
  exact ⟨⟨Rbit, fun α β cI c0 c1 c2 => partA α β cI c0 c1 c2⟩,
    ⟨Rph, fun α β cI c0 c1 c2 => partB α β cI c0 c1 c2⟩⟩
