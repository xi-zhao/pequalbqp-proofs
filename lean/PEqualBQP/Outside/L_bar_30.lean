import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_bar_30
open PEqualBQP

def pt (i j : Fin 2) : Bits 2 := ![i, j]

lemma pt_eta (x : Bits 2) : x = pt (x 0) (x 1) := by
  funext i; fin_cases i <;> rfl

lemma univ_bits2 : (Finset.univ : Finset (Bits 2)) = {pt 0 0, pt 0 1, pt 1 0, pt 1 1} := by
  decide

lemma sum_bits2 (f : Bits 2 → ℂ) :
    ∑ x, f x = f (pt 0 0) + f (pt 0 1) + f (pt 1 0) + f (pt 1 1) := by
  rw [univ_bits2]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

@[simp] lemma pt_0 (i j : Fin 2) : pt i j 0 = i := rfl
@[simp] lemma pt_1 (i j : Fin 2) : pt i j 1 = j := rfl

def loc (A B : Matrix (Fin 2) (Fin 2) ℂ) : Op 2 := Matrix.of fun x y => A (x 0) (y 0) * B (x 1) (y 1)

lemma loc_mul (A B C D : Matrix (Fin 2) (Fin 2) ℂ) : loc A B * loc C D = loc (A * C) (B * D) := by
  ext x y
  simp only [Matrix.mul_apply, loc, Matrix.of_apply, sum_bits2, pt_0, pt_1, Fin.sum_univ_two]
  ring


lemma pt_inj (a b c d : Fin 2) : pt a b = pt c d ↔ a = c ∧ b = d := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

def det2 (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := g 0 0 * g 1 1 - g 0 1 * g 1 0

def adj2 (g : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![g 1 1, -g 0 1; -g 1 0, g 0 0]

lemma adj2_mul (g : Matrix (Fin 2) (Fin 2) ℂ) : adj2 g * g = det2 g • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adj2, det2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma mul_adj2 (g : Matrix (Fin 2) (Fin 2) ℂ) : g * adj2 g = det2 g • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adj2, det2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma det2_mul (g h : Matrix (Fin 2) (Fin 2) ℂ) : det2 (g * h) = det2 g * det2 h := by
  simp [det2, Matrix.mul_apply, Fin.sum_univ_two]; ring

lemma det2_adj (g : Matrix (Fin 2) (Fin 2) ℂ) : det2 (adj2 g) = det2 g := by
  simp [det2, adj2]; ring

lemma loc_smul_one (a b : ℂ) :
    loc (a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (b • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (a * b) • (1 : Op 2) := by
  ext x y
  rw [pt_eta x, pt_eta y]
  generalize x 0 = x0; generalize x 1 = x1; generalize y 0 = y0; generalize y 1 = y1
  fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
    simp [loc, Matrix.one_apply, pt_inj]

def swapM : Op 2 := Matrix.of (fun x y : PEqualBQP.Bits 2 => if x (0 : Fin 2) = y (1 : Fin 2) ∧ x (1 : Fin 2) = y (0 : Fin 2) then (1 : ℂ) else 0)

lemma loc_swap_loc (X Y Z W : Matrix (Fin 2) (Fin 2) ℂ) (x y : Bits 2) :
    (loc X Y * swapM * loc Z W) x y = (X * W) (x 0) (y 1) * (Y * Z) (x 1) (y 0) := by
  rw [pt_eta x, pt_eta y]
  generalize x 0 = x0; generalize x 1 = x1; generalize y 0 = y0; generalize y 1 = y1
  simp only [Matrix.mul_apply, sum_bits2, loc, swapM, Matrix.of_apply, pt_0, pt_1, Fin.sum_univ_two]
  simp
  ring

def czs (x : Bits 2) : ℂ := if x 0 = 1 ∧ x 1 = 1 then -1 else 1

def czM : Op 2 := Matrix.of fun x y => if x = y then czs x else 0

lemma mul_czM (N : Op 2) (x y : Bits 2) : (N * czM) x y = N x y * czs y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · simp [czM]
  · intro z _ hz; simp [czM, hz]
  · simp

lemma czM_mul (N : Op 2) (x y : Bits 2) : (czM * N) x y = czs x * N x y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · simp [czM]
  · intro z _ hz; simp [czM, Ne.symm hz]
  · simp


lemma onQ0 (g : Matrix (Fin 2) (Fin 2) ℂ) : onQubit (0 : Fin 2) g = loc g 1 := by
  ext x y
  rw [pt_eta x, pt_eta y]
  generalize x 0 = x0; generalize x 1 = x1; generalize y 0 = y0; generalize y 1 = y1
  fin_cases x1 <;> fin_cases y1 <;> simp [onQubit, loc, Matrix.one_apply, Fin.forall_fin_two]

lemma onQ1 (g : Matrix (Fin 2) (Fin 2) ℂ) : onQubit (1 : Fin 2) g = loc 1 g := by
  ext x y
  rw [pt_eta x, pt_eta y]
  generalize x 0 = x0; generalize x 1 = x1; generalize y 0 = y0; generalize y 1 = y1
  fin_cases x0 <;> fin_cases y0 <;> simp [onQubit, loc, Matrix.one_apply, Fin.forall_fin_two]

lemma cz01 : (Gate.CZ (0 : Fin 2) 1).mat = czM := by
  ext x y
  rw [pt_eta x, pt_eta y]
  generalize x 0 = x0; generalize x 1 = x1; generalize y 0 = y0; generalize y 1 = y1
  fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
    simp [Gate.mat, controlled, czM, czs, matZ, pt_inj, Fin.forall_fin_two]

lemma cz10 : (Gate.CZ (1 : Fin 2) 0).mat = czM := by
  ext x y
  rw [pt_eta x, pt_eta y]
  generalize x 0 = x0; generalize x 1 = x1; generalize y 0 = y0; generalize y 1 = y1
  fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
    simp [Gate.mat, controlled, czM, czs, matZ, pt_inj, Fin.forall_fin_two]

lemma sq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

lemma sq2ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  have : Real.sqrt 2 ≠ 0 := by positivity
  exact_mod_cast this

lemma cnot01 : (Gate.CNOT (0 : Fin 2) 1).mat = loc 1 matH * czM * loc 1 matH := by
  ext x y
  rw [Matrix.mul_apply, sum_bits2]
  simp only [mul_czM]
  rw [pt_eta x, pt_eta y]
  generalize x 0 = x0; generalize x 1 = x1; generalize y 0 = y0; generalize y 1 = y1
  fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
    simp [Gate.mat, controlled, czs, matX, matH, loc, pt_inj, Fin.forall_fin_two, Matrix.one_apply] <;>
    field_simp <;> first | exact sq2 | ring1 | linear_combination sq2 | linear_combination (-1 : ℂ) * sq2


lemma cnot10 : (Gate.CNOT (1 : Fin 2) 0).mat = loc matH 1 * czM * loc matH 1 := by
  ext x y
  rw [Matrix.mul_apply, sum_bits2]
  simp only [mul_czM]
  rw [pt_eta x, pt_eta y]
  generalize x 0 = x0; generalize x 1 = x1; generalize y 0 = y0; generalize y 1 = y1
  fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
    simp [Gate.mat, controlled, czs, matX, matH, loc, pt_inj, Fin.forall_fin_two, Matrix.one_apply] <;>
    field_simp <;> first | exact sq2 | ring1 | linear_combination sq2 | linear_combination (-1 : ℂ) * sq2

lemma degen_cnot (a : Fin 2) : (Gate.CNOT a a).mat = loc 1 1 := by
  rw [show loc 1 1 = loc ((1:ℂ) • 1) ((1:ℂ) • 1) by simp, loc_smul_one]
  ext x y; simp [Gate.mat, controlled, Matrix.one_apply]

lemma degen_cz (a : Fin 2) : (Gate.CZ a a).mat = loc 1 1 := by
  rw [show loc 1 1 = loc ((1:ℂ) • 1) ((1:ℂ) • 1) by simp, loc_smul_one]
  ext x y; simp [Gate.mat, controlled, Matrix.one_apply]


lemma loc_one : loc 1 1 = (1 : Op 2) := by
  rw [show loc 1 1 = loc ((1:ℂ) • 1) ((1:ℂ) • 1) by simp, loc_smul_one, one_mul, one_smul]

lemma omega_ne : omega ≠ 0 := by
  unfold omega
  apply div_ne_zero _ sq2ne
  intro h
  have := congrArg Complex.re h
  simp at this

lemma det_H : det2 matH ≠ 0 := by
  unfold det2 matH
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have : 1 / (Real.sqrt 2 : ℂ) * (-1 / (Real.sqrt 2 : ℂ)) - 1 / (Real.sqrt 2 : ℂ) * (1 / (Real.sqrt 2 : ℂ)) = -1 := by
    field_simp
    linear_combination h2
  rw [this]; norm_num

lemma det_S : det2 matS ≠ 0 := by simp [det2, matS]
lemma det_Sdg : det2 matSdg ≠ 0 := by simp [det2, matSdg]
lemma det_T : det2 matT ≠ 0 := by simp [det2, matT, omega_ne]
lemma det_Tdg : det2 matTdg ≠ 0 := by simp [det2, matTdg, omega_ne]
lemma det_X : det2 matX ≠ 0 := by simp [det2, matX]
lemma det_Z : det2 matZ ≠ 0 := by simp [det2, matZ]
lemma det_one : det2 (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by simp [det2]

lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

def Loc (L : Op 2) : Prop := ∃ A B, det2 A ≠ 0 ∧ det2 B ≠ 0 ∧ L = loc A B

lemma Loc_mul {L L' : Op 2} (h : Loc L) (h' : Loc L') : Loc (L * L') := by
  obtain ⟨A, B, hA, hB, rfl⟩ := h
  obtain ⟨C, D, hC, hD, rfl⟩ := h'
  exact ⟨A * C, B * D, by rw [det2_mul]; exact mul_ne_zero hA hC,
    by rw [det2_mul]; exact mul_ne_zero hB hD, loc_mul A B C D⟩

lemma Loc_one : Loc 1 := ⟨1, 1, det_one, det_one, loc_one.symm⟩

lemma Loc_q (q : Fin 2) (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : det2 g ≠ 0) : Loc (onQubit q g) := by
  fin_cases q
  · exact ⟨g, 1, hg, det_one, onQ0 g⟩
  · exact ⟨1, g, det_one, hg, onQ1 g⟩

def Shape : ℕ → Op 2 → Prop
  | 0, U => Loc U
  | 1, U => ∃ L L', Loc L ∧ Loc L' ∧ U = L * czM * L'
  | 2, U => ∃ L L' L'', Loc L ∧ Loc L' ∧ Loc L'' ∧ U = L * czM * L' * czM * L''
  | _ + 3, _ => True

lemma shape_loc (k : ℕ) (L U : Op 2) (hL : Loc L) (h : Shape k U) : Shape k (L * U) := by
  match k, h with
  | 0, h => exact Loc_mul hL h
  | 1, ⟨L1, L2, h1, h2, hU⟩ =>
    exact ⟨L * L1, L2, Loc_mul hL h1, h2, by rw [hU]; simp only [Matrix.mul_assoc]⟩
  | 2, ⟨L1, L2, L3, h1, h2, h3, hU⟩ =>
    exact ⟨L * L1, L2, L3, Loc_mul hL h1, h2, h3, by rw [hU]; simp only [Matrix.mul_assoc]⟩
  | _ + 3, _ => trivial

lemma shape_ent (k : ℕ) (G1 G2 U : Op 2) (h1 : Loc G1) (h2 : Loc G2) (h : Shape k U) :
    Shape (k + 1) (G1 * czM * G2 * U) := by
  match k, h with
  | 0, h => exact ⟨G1, G2 * U, h1, Loc_mul h2 h, by simp only [Matrix.mul_assoc]⟩
  | 1, ⟨L1, L2, h1', h2', hU⟩ =>
    exact ⟨G1, G2 * L1, L2, h1, Loc_mul h2 h1', h2', by rw [hU]; simp only [Matrix.mul_assoc]⟩
  | 2, _ => trivial
  | _ + 3, _ => trivial

def ent (g : Gate 2) : Bool := PEqualBQP.Gate.casesOn (motive := fun _ => Bool) g (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun a b => decide (a ≠ b)) (fun a b => decide (a ≠ b))

lemma step (g : Gate 2) (k : ℕ) (U : Op 2) (h : Shape k U) :
    Shape (k + if ent g then 1 else 0) (g.mat * U) := by
  cases g with
  | H q => exact shape_loc k _ U (Loc_q q _ det_H) h
  | S q => exact shape_loc k _ U (Loc_q q _ det_S) h
  | Sdg q => exact shape_loc k _ U (Loc_q q _ det_Sdg) h
  | T q => exact shape_loc k _ U (Loc_q q _ det_T) h
  | Tdg q => exact shape_loc k _ U (Loc_q q _ det_Tdg) h
  | X q => exact shape_loc k _ U (Loc_q q _ det_X) h
  | Z q => exact shape_loc k _ U (Loc_q q _ det_Z) h
  | CNOT a b =>
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · show Shape (k + 0) _
      rw [degen_cnot, loc_one]; simpa using h
    · show Shape (k + 1) _
      rw [cnot01]
      exact shape_ent k _ _ U ⟨1, matH, det_one, det_H, rfl⟩ ⟨1, matH, det_one, det_H, rfl⟩ h
    · show Shape (k + 1) _
      rw [cnot10]
      exact shape_ent k _ _ U ⟨matH, 1, det_H, det_one, rfl⟩ ⟨matH, 1, det_H, det_one, rfl⟩ h
    · show Shape (k + 0) _
      rw [degen_cnot, loc_one]; simpa using h
  | CZ a b =>
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · show Shape (k + 0) _
      rw [degen_cz, loc_one]; simpa using h
    · show Shape (k + 1) _
      rw [cz01, show czM = 1 * czM * 1 by simp]
      exact shape_ent k _ _ U Loc_one Loc_one h
    · show Shape (k + 1) _
      rw [cz10, show czM = 1 * czM * 1 by simp]
      exact shape_ent k _ _ U Loc_one Loc_one h
    · show Shape (k + 0) _
      rw [degen_cz, loc_one]; simpa using h

lemma fold (C : Circuit 2) : ∀ (k : ℕ) (U : Op 2), Shape k U →
    Shape (k + C.countP ent) (C.foldl (fun U g => g.mat * U) U) := by
  induction C with
  | nil => intro k U h; simpa using h
  | cons g C ih =>
    intro k U h
    rw [List.foldl_cons, List.countP_cons]
    have := ih _ _ (step g k U h)
    rw [show k + (List.countP ent C + if ent g = true then 1 else 0) =
      k + (if ent g = true then 1 else 0) + List.countP ent C by ring]
    exact this


def SliceZ (M : Op 2) : Prop :=
  ∀ i0 j1 : Fin 2, M (pt i0 0) (pt 0 j1) * M (pt i0 1) (pt 1 j1) = M (pt i0 0) (pt 1 j1) * M (pt i0 1) (pt 0 j1)

lemma final (L L' M : Op 2) (hL : Loc L) (hL' : Loc L') (hs : SliceZ M) (hM : M ≠ 0) (c : ℂ)
    (h : L * M * L' = c • swapM) : False := by
  obtain ⟨A, B, hA, hB, rfl⟩ := hL
  obtain ⟨C, D, hC, hD, rfl⟩ := hL'
  have e1 : loc (adj2 A) (adj2 B) * (loc A B * M * loc C D) * loc (adj2 C) (adj2 D) =
      ((det2 A * det2 B) * (det2 C * det2 D)) • M := by
    rw [show loc (adj2 A) (adj2 B) * (loc A B * M * loc C D) * loc (adj2 C) (adj2 D) =
      (loc (adj2 A) (adj2 B) * loc A B) * M * (loc C D * loc (adj2 C) (adj2 D)) by
        simp only [Matrix.mul_assoc]]
    rw [loc_mul, loc_mul, adj2_mul, adj2_mul, mul_adj2, mul_adj2, loc_smul_one, loc_smul_one]
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    congr 1; ring
  have key : ((det2 A * det2 B) * (det2 C * det2 D)) • M =
      c • (loc (adj2 A) (adj2 B) * swapM * loc (adj2 C) (adj2 D)) := by
    rw [← e1, h, Matrix.mul_smul, Matrix.smul_mul]
  set k := (det2 A * det2 B) * (det2 C * det2 D) with hkdef
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) (mul_ne_zero hC hD)
  set Q := adj2 A * adj2 D with hQ
  set P := adj2 B * adj2 C with hP
  have hdP : det2 P ≠ 0 := by
    rw [hP, det2_mul, det2_adj, det2_adj]; exact mul_ne_zero hB hC
  have hdQ : det2 Q ≠ 0 := by
    rw [hQ, det2_mul, det2_adj, det2_adj]; exact mul_ne_zero hA hD
  have entry : ∀ x y, M x y = c * (Q (x 0) (y 1) * P (x 1) (y 0)) / k := by
    intro x y
    have := congrFun (congrFun key x) y
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    rw [loc_swap_loc] at this
    rw [eq_div_iff hk, mul_comm, this]
  have hq : ∀ i0 j1, c * Q i0 j1 = 0 := by
    intro i0 j1
    have h1 := hs i0 j1
    simp only [entry, pt_0, pt_1] at h1
    field_simp at h1
    have h2 : (c * Q i0 j1) ^ 2 * det2 P = 0 := by
      unfold det2
      linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact pow_eq_zero_iff (by norm_num) |>.mp h3
    · exact absurd h3 hdP
  by_cases hc : c = 0
  · apply hM
    ext x y
    rw [entry]; simp [hc]
  · apply hdQ
    have : ∀ i j, Q i j = 0 := fun i j => (mul_eq_zero.mp (hq i j)).resolve_left hc
    simp [det2, this]

lemma slice_one : SliceZ (1 : Op 2) := by
  intro i0 j1
  fin_cases i0 <;> fin_cases j1 <;> simp [Matrix.one_apply, pt_inj]

lemma slice_cz : SliceZ czM := by
  intro i0 j1
  fin_cases i0 <;> fin_cases j1 <;> simp [czM, pt_inj]

lemma czloccz (E F : Matrix (Fin 2) (Fin 2) ℂ) (x y : Bits 2) :
    (czM * loc E F * czM) x y = czs x * (E (x 0) (y 0) * F (x 1) (y 1)) * czs y := by
  rw [mul_czM, czM_mul]; rfl

lemma slice_czlcz (E F : Matrix (Fin 2) (Fin 2) ℂ) : SliceZ (czM * loc E F * czM) := by
  intro i0 j1
  simp only [czloccz, pt_0, pt_1]
  ring

lemma exists_ne_of_det (E : Matrix (Fin 2) (Fin 2) ℂ) (h : det2 E ≠ 0) : ∃ i j, E i j ≠ 0 := by
  by_contra hc
  apply h
  have h0 : ∀ i j, E i j = 0 := fun i j => by
    by_contra h'
    exact hc ⟨i, j, h'⟩
  simp [det2, h0]

lemma czs_ne (x : Bits 2) : czs x ≠ 0 := by
  unfold czs; split_ifs <;> norm_num

lemma ne_czlcz (E F : Matrix (Fin 2) (Fin 2) ℂ) (hE : det2 E ≠ 0) (hF : det2 F ≠ 0) :
    czM * loc E F * czM ≠ 0 := by
  obtain ⟨i, j, hij⟩ := exists_ne_of_det E hE
  obtain ⟨k, l, hkl⟩ := exists_ne_of_det F hF
  intro h
  have := congrFun (congrFun h (pt i k)) (pt j l)
  rw [czloccz] at this
  simp only [pt_0, pt_1, Matrix.zero_apply] at this
  exact mul_ne_zero (mul_ne_zero (czs_ne _) (mul_ne_zero hij hkl)) (czs_ne _) this

lemma ne_one : (1 : Op 2) ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this

lemma ne_cz : czM ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [czM, czs] at this

end PEqualBQP.Outside.L_bar_30

open PEqualBQP PEqualBQP.Outside.L_bar_30

theorem PEqualBQP.Outside.L_bar_30 : ¬ (∃ (C : PEqualBQP.Circuit 2) (c : ℂ), C.countP (fun g => PEqualBQP.Gate.casesOn (motive := fun _ => Bool) g (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun a b => decide (a ≠ b)) (fun a b => decide (a ≠ b))) ≤ 2 ∧ PEqualBQP.Circuit.mat C = c • Matrix.of (fun x y : PEqualBQP.Bits 2 => if x (0 : Fin 2) = y (1 : Fin 2) ∧ x (1 : Fin 2) = y (0 : Fin 2) then (1 : ℂ) else 0)) := by
  rintro ⟨C, c, hcount, hmat⟩
  have hc2 : C.countP ent ≤ 2 := hcount
  have hS : Shape (0 + C.countP ent) (Circuit.mat C) := fold C 0 1 Loc_one
  rw [Nat.zero_add] at hS
  rw [hmat] at hS
  generalize C.countP ent = k at hS hc2
  interval_cases k
  · exact final _ 1 1 hS Loc_one slice_one ne_one c (by rw [Matrix.mul_one, Matrix.mul_one]; rfl)
  · obtain ⟨L, L', hL, hL', hU⟩ := hS
    exact final L L' czM hL hL' slice_cz ne_cz c hU.symm
  · obtain ⟨L, L', L'', hL, hL', hL'', hU⟩ := hS
    obtain ⟨E, F, hE, hF, rfl⟩ := hL'
    refine final L L'' (czM * loc E F * czM) hL hL'' (slice_czlcz E F) (ne_czlcz E F hE hF) c ?_
    have hU' : c • swapM = L * czM * loc E F * czM * L'' := hU
    rw [hU']; simp only [Matrix.mul_assoc]
