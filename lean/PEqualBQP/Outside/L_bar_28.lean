import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_bar_28
open PEqualBQP

theorem circuit_out_snoc {n : ℕ} (C : Circuit n) (g : Gate n) :
    Circuit.out (C ++ [g]) = g.mat.mulVec (Circuit.out C) := by
  unfold Circuit.out
  have hmat : Circuit.mat (C ++ [g]) = g.mat * Circuit.mat C := by
    simp only [Circuit.mat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hmat, ← Matrix.mulVec_mulVec]

def Mono {n : ℕ} (v : Amp n) : Prop := ∃ (y : Bits n) (φ : ℂ), φ ≠ 0 ∧ v = φ • ket y

theorem col {n : ℕ} (M : Op n) (y : Bits n) : M.mulVec (ket y) = fun x => M x y := by
  funext x
  simp [Matrix.mulVec, dotProduct, ket]

theorem mono_of_col {n : ℕ} (M : Op n) (y y' : Bits n) (h0 : ∀ x, x ≠ y' → M x y = 0)
    (h1 : M y' y ≠ 0) : Mono (M.mulVec (ket y)) := by
  refine ⟨y', M y' y, h1, ?_⟩
  rw [col]
  funext x
  by_cases hx : x = y'
  · subst hx; simp [ket]
  · simp [ket, hx, h0 x hx]

theorem mono_apply {n : ℕ} (M : Op n) (hcol : ∀ y, Mono (M.mulVec (ket y))) (v : Amp n)
    (hv : Mono v) : Mono (M.mulVec v) := by
  obtain ⟨y, φ, hφ, rfl⟩ := hv
  obtain ⟨y', ψ, hψ, h⟩ := hcol y
  refine ⟨y', φ * ψ, mul_ne_zero hφ hψ, ?_⟩
  rw [Matrix.mulVec_smul, h, smul_smul]

theorem onQubit_col {n : ℕ} (q : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ) (σ : Fin 2 → Fin 2)
    (hz : ∀ a b, a ≠ σ b → g a b = 0) (hnz : ∀ b, g (σ b) b ≠ 0) (y : Bits n) :
    Mono ((onQubit q g).mulVec (ket y)) := by
  apply mono_of_col _ y (Function.update y q (σ (y q)))
  · intro x hx
    simp only [onQubit, Matrix.of_apply]
    split_ifs with h
    · apply hz
      intro hxq
      apply hx
      funext j
      by_cases hj : j = q
      · subst hj; simp [hxq]
      · simp [Function.update_of_ne hj, h j hj]
    · rfl
  · simp only [onQubit, Matrix.of_apply]
    rw [if_pos (fun j hj => Function.update_of_ne hj _ _)]
    simpa using hnz (y q)

theorem controlled_col {n : ℕ} (c t : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ) (σ : Fin 2 → Fin 2)
    (hz : ∀ a b, a ≠ σ b → g a b = 0) (hnz : ∀ b, g (σ b) b ≠ 0) (y : Bits n) :
    Mono ((controlled c t g).mulVec (ket y)) := by
  by_cases hct : c = t
  · apply mono_of_col _ y y
    · intro x hx; simp [controlled, hct, hx]
    · simp [controlled, hct]
  by_cases hyc : y c = 0
  · apply mono_of_col _ y y
    · intro x hx
      simp only [controlled, Matrix.of_apply, hct, if_false]
      split_ifs with h1 h2
      · rfl
      · exact absurd (h2 c hct) (by rw [hyc]; exact h1)
      · rfl
    · simp [controlled, hct, hyc]
  · apply mono_of_col _ y (Function.update y t (σ (y t)))
    · intro x hx
      simp only [controlled, Matrix.of_apply, hct, if_false]
      split_ifs with h1 h0 h2
      · exact absurd (by rw [← h0]; exact h1) hyc
      · rfl
      · apply hz
        intro hxt
        apply hx
        funext j
        by_cases hj : j = t
        · subst hj; simp [hxt]
        · simp [Function.update_of_ne hj, h2 j hj]
      · rfl
    · simp only [controlled, Matrix.of_apply, hct, if_false]
      rw [Function.update_of_ne hct, if_neg hyc,
        if_pos (fun j hj => Function.update_of_ne hj _ _)]
      simpa using hnz (y t)

theorem gate_col {n : ℕ} (g : Gate n) (hg : ∀ q, g ≠ Gate.H q) (y : Bits n) :
    Mono (g.mat.mulVec (ket y)) := by
  have hom : omega ≠ 0 := by
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    have h1 : (1 + Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    simp only [omega]
    exact div_ne_zero h1 h2
  cases g with
  | H q => exact absurd rfl (hg q)
  | S q =>
    exact onQubit_col q _ id (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [matS])
      (by intro b; fin_cases b <;> simp [matS]) y
  | Sdg q =>
    exact onQubit_col q _ id (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [matSdg])
      (by intro b; fin_cases b <;> simp [matSdg]) y
  | T q =>
    exact onQubit_col q _ id (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [matT])
      (by intro b; fin_cases b <;> simp [matT, hom]) y
  | Tdg q =>
    exact onQubit_col q _ id (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [matTdg])
      (by intro b; fin_cases b <;> simp [matTdg, hom]) y
  | X q =>
    exact onQubit_col q _ (fun b => 1 - b)
      (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [matX])
      (by intro b; fin_cases b <;> simp [matX]) y
  | Z q =>
    exact onQubit_col q _ id (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [matZ])
      (by intro b; fin_cases b <;> simp [matZ]) y
  | CNOT c t =>
    exact controlled_col c t _ (fun b => 1 - b)
      (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [matX])
      (by intro b; fin_cases b <;> simp [matX]) y
  | CZ c t =>
    exact controlled_col c t _ id (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [matZ])
      (by intro b; fin_cases b <;> simp [matZ]) y

theorem circuit_mono {n : ℕ} (C : Circuit n) (hC : ∀ q : Fin n, Gate.H q ∉ C) :
    Mono (Circuit.out C) := by
  induction C using List.reverseRecOn with
  | nil =>
    refine ⟨0, 1, one_ne_zero, ?_⟩
    funext x
    simp [Circuit.out, Circuit.mat, ket0, ket]
  | append_singleton C g ih =>
    rw [circuit_out_snoc]
    apply mono_apply _ (gate_col g ?_)
    · exact ih (fun q hq => hC q (List.mem_append_left _ hq))
    · intro q hq
      subst hq
      exact hC q (List.mem_append_right _ (List.mem_singleton_self _))

end PEqualBQP.Outside.L_bar_28

theorem PEqualBQP.Outside.L_bar_28 : ¬ (∃ (n : ℕ) (C : PEqualBQP.Circuit n) (c : ℂ), 1 ≤ n ∧ (∀ q : Fin n, PEqualBQP.Gate.H q ∉ C) ∧ PEqualBQP.Circuit.out C = c • PEqualBQP.magicT n) := by
  rintro ⟨n, C, c, hn, hC, hout⟩
  obtain ⟨y, φ, hφ, hy⟩ := PEqualBQP.Outside.L_bar_28.circuit_mono C hC
  have hom : PEqualBQP.omega ≠ 0 := by
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    have h1 : (1 + Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    simp only [PEqualBQP.omega]
    exact div_ne_zero h1 h2
  have hmag : ∀ z, PEqualBQP.magicT n z ≠ 0 := by
    intro z
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    simp only [PEqualBQP.magicT]
    exact div_ne_zero (pow_ne_zero _ hom) (pow_ne_zero _ h2)
  have e := hy.symm.trans hout
  have hy1 := congrFun e y
  simp [PEqualBQP.ket] at hy1
  have hc : c ≠ 0 := by
    intro hc; rw [hc] at hy1; simp at hy1; exact hφ hy1
  let q0 : Fin n := ⟨0, by omega⟩
  let z := Function.update y q0 (1 - y q0)
  have hz : z ≠ y := by
    intro h
    have := congrFun h q0
    simp only [z, Function.update_self] at this
    revert this; generalize y q0 = b; fin_cases b <;> decide
  have hz1 := congrFun e z
  simp [PEqualBQP.ket, hz] at hz1
  rcases hz1 with h | h
  · exact hc h
  · exact hmag z h
