import OMAStatements.S_mo_359145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_359145.main := by
  intro X H _ _ _ eval _ hinf ε _ hε1 C
  let K : Submodule ℝ H := Submodule.span ℝ (C : Set H)
  haveI : FiniteDimensional ℝ K := FiniteDimensional.span_finset ℝ C
  have hK : Kᗮ ≠ ⊥ := by
    intro h
    rw [Submodule.orthogonal_eq_bot_iff] at h
    apply hinf
    have : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := h ▸ inferInstance
    exact Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl)
  obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  refine ⟨‖v‖⁻¹ • v, ?_, fun c hc => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]
  · have hcK : c ∈ K := Submodule.subset_span hc
    have horth : inner ℝ (‖v‖⁻¹ • v) c = 0 := by
      rw [real_inner_smul_left, (Submodule.mem_orthogonal' K v).mp hvK c hcK, mul_zero]
    have h1 : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]
    have hsq := norm_sub_sq_eq_norm_sq_add_norm_sq_real horth
    rw [h1] at hsq
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (‖v‖⁻¹ • v - c), sq_nonneg ‖c‖]
