import PEqualBQP.Defs
import Mathlib.Tactic

namespace PEqualBQP.Outside.L_bar_17
open PEqualBQP

lemma sum_bits2 (f : Bits 2 → ℂ) :
    ∑ x, f x = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [Fintype.sum_equiv (piFinTwoEquiv (fun _ => Fin 2)) f (fun p => f ![p.1, p.2])]
  · rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    ring
  · intro x
    congr 1
    funext i
    fin_cases i <;> rfl

lemma mulVec_bits2 (M : Op 2) (v : Amp 2) (x : Bits 2) :
    Matrix.mulVec M v x = M x ![0, 0] * v ![0, 0] + M x ![0, 1] * v ![0, 1]
      + M x ![1, 0] * v ![1, 0] + M x ![1, 1] * v ![1, 1] := by
  rw [Matrix.mulVec, dotProduct, sum_bits2]

lemma vec_eq_zero (a b : Fin 2) : (![a, b] : Bits 2) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    funext i; fin_cases i <;> rfl

lemma vec_eq_vec (a b c d : Fin 2) : (![a, b] : Bits 2) = ![c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

noncomputable def bell : Circuit 2 := [Gate.H (0 : Fin 2), Gate.CNOT 0 1]

lemma bell_clifford : Circuit.IsClifford bell := by
  intro g hg
  simp [bell] at hg
  rcases hg with rfl | rfl <;> rfl

lemma bell_out (x : Bits 2) :
    Circuit.out bell x = if x = ![0, 0] ∨ x = ![1, 1] then 1 / (↑√2 : ℂ) else 0 := by
  have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  rw [hx]
  generalize x 0 = a
  generalize x 1 = b
  simp only [bell, Circuit.out, Circuit.mat, List.foldl_cons, List.foldl_nil, mul_one,
    ← Matrix.mulVec_mulVec]
  simp only [mulVec_bits2, Gate.mat, onQubit, controlled, matH, matX, ket0, vec_eq_zero, vec_eq_vec,
    Matrix.of_apply, Fin.forall_fin_two]
  fin_cases a <;> fin_cases b <;> simp

end PEqualBQP.Outside.L_bar_17

theorem PEqualBQP.Outside.L_bar_17 : ¬ (∀ C : PEqualBQP.Circuit 2, PEqualBQP.Circuit.IsClifford C → ∃ u v : PEqualBQP.Amp 1, ∀ x : PEqualBQP.Bits 2, PEqualBQP.Circuit.out C x = u (fun _ => x (0 : Fin 2)) * v (fun _ => x (1 : Fin 2))) := by
  open PEqualBQP PEqualBQP.Outside.L_bar_17 in
  intro h
  obtain ⟨u, v, huv⟩ := h bell bell_clifford
  have h00 := huv ![0, 0]
  have h01 := huv ![0, 1]
  have h10 := huv ![1, 0]
  have h11 := huv ![1, 1]
  simp only [bell_out, vec_eq_vec] at h00 h01 h10 h11
  simp at h00 h01 h10 h11
  have hs : (↑√2 : ℂ)⁻¹ ≠ 0 := by simp
  rcases h01 with h | h
  · rw [h, zero_mul] at h00; exact hs h00
  · rw [h, mul_zero] at h11; exact hs h11
