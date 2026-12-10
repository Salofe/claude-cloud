import OMAStatements.S_mo_359145
import Mathlib

/-! The span `K` of the finite set `C` is finite dimensional, hence a proper closed subspace of the
infinite-dimensional space, so its orthogonal complement contains a unit vector `f`. By Pythagoras
`‖f - c‖² = 1 + ‖c‖² ≥ 1 > ε²` for every `c ∈ C`. -/

theorem OMA.solution : type_of% @OMA.S_mo_359145.main := by
  intro X H _ _ _ eval _ hinf ε hε hε1 C
  classical
  let K : Submodule ℝ H := Submodule.span ℝ (C : Set H)
  haveI : FiniteDimensional ℝ K := FiniteDimensional.span_finset ℝ C
  have hK : K ≠ ⊤ := by
    intro h
    apply hinf
    have : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := h ▸ inferInstance
    exact Module.Finite.equiv (LinearEquiv.ofTop (⊤ : Submodule ℝ H) rfl)
  have hKo : Kᗮ ≠ ⊥ := fun h => hK (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKo
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  refine ⟨‖g‖⁻¹ • g, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgn.ne']
  · intro c hc
    have hcK : c ∈ K := Submodule.subset_span hc
    have hfK : ‖g‖⁻¹ • g ∈ Kᗮ := Kᗮ.smul_mem _ hg
    have hin : inner ℝ (‖g‖⁻¹ • g) c = 0 := by
      rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal hcK hfK
    have hn1 : ‖‖g‖⁻¹ • g‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgn.ne']
    have hsq := norm_sub_sq_eq_norm_sq_add_norm_sq_real hin
    rw [hn1] at hsq
    rw [dist_eq_norm]
    have h1 : 1 ≤ ‖‖g‖⁻¹ • g - c‖ ^ 2 := by nlinarith [sq_nonneg ‖c‖]
    have h2 : 0 ≤ ‖‖g‖⁻¹ • g - c‖ := norm_nonneg _
    nlinarith
