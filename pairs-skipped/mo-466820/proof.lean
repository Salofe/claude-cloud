import OMAStatements.S_mo_466820
import Mathlib

namespace OMA.Helpers

theorem mo466820_forward (X : ℝ → ℝ) (hX : ∀ t : ℝ, 0 < t → HasDerivAt X (-(X t) / t) t) :
    ∃ c : ℝ, ∀ t : ℝ, 0 < t → X t = c / t := by
  have hg : ∀ t : ℝ, 0 < t → HasDerivAt (fun s => s * X s) 0 t := by
    intro t ht
    have h := (hasDerivAt_id t).mul (hX t ht)
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  obtain ⟨a, ha⟩ := (isOpen_Ioi (a := (0 : ℝ))).exists_is_const_of_deriv_eq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected
    (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hg t ht).deriv)
  refine ⟨a, fun t ht => ?_⟩
  have h1 : t * X t = a := ha t ht
  field_simp
  linarith

theorem mo466820_backward (X : ℝ → ℝ) (c : ℝ) (hX : ∀ t : ℝ, 0 < t → X t = c / t) :
    ∀ t : ℝ, 0 < t → HasDerivAt X (-(X t) / t) t := by
  intro t ht
  have h := (hasDerivAt_inv (ne_of_gt ht)).const_mul c
  have hev : X =ᶠ[nhds t] fun s => c * s⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [hX s hs, div_eq_mul_inv]
  have h2 := h.congr_of_eventuallyEq hev
  refine h2.congr_deriv ?_
  rw [hX t ht]
  field_simp

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_466820.main := by
  intro X
  constructor
  · exact mo466820_forward X
  · rintro ⟨c, hc⟩
    exact mo466820_backward X c hc
