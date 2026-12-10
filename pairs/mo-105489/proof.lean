import OMAStatements.S_mo_105489
import Mathlib

/-! Chain rule on `w.symm ∘ w = id` near `z` gives `(w⁻¹)'(w z) = (w' z)⁻¹`; with the argument
condition, `(D⁻¹)^h = (D^h)⁻¹ = D^(-h)`. Substitute `u = w z`. -/

namespace OMA.Helpers

theorem field105489_inv (w : OpenPartialHomeomorph ℂ ℂ)
    (hw : ∀ z ∈ w.source, DifferentiableAt ℂ w z)
    (hs : ∀ u ∈ w.target, DifferentiableAt ℂ w.symm u) (z : ℂ) (hz : z ∈ w.source) :
    deriv w.symm (w z) * deriv w z = 1 := by
  have h1 : HasDerivAt (w.symm ∘ w) (deriv w.symm (w z) * deriv w z) z :=
    (hs (w z) (w.map_source hz)).hasDerivAt.comp z (hw z hz).hasDerivAt
  have h2 : HasDerivAt (w.symm ∘ w) 1 z :=
    (hasDerivAt_id z).congr_of_eventuallyEq ((w.eventually_left_inverse hz).mono fun y hy => hy)
  exact h1.unique h2

theorem field105489_pow (w : OpenPartialHomeomorph ℂ ℂ) (h : ℝ)
    (hw : ∀ z ∈ w.source, DifferentiableAt ℂ w z)
    (hs : ∀ u ∈ w.target, DifferentiableAt ℂ w.symm u)
    (harg : ∀ z ∈ w.source, (deriv w z).arg ≠ Real.pi) (z : ℂ) (hz : z ∈ w.source) :
    (deriv w.symm (w z)) ^ (h : ℂ) = (deriv w z) ^ (-(h : ℂ)) := by
  have e := field105489_inv w hw hs z hz
  have : deriv w.symm (w z) = (deriv w z)⁻¹ := eq_inv_of_mul_eq_one_left e
  rw [this, Complex.inv_cpow _ _ (harg z hz), Complex.cpow_neg]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_105489.main := by
  intro w h f g hw hs harg
  constructor
  · intro H u hu
    have hz := w.map_target hu
    have := H _ hz
    rw [w.right_inv hu] at this
    rw [this, ← field105489_pow w h hw hs harg _ hz, w.right_inv hu]
  · intro H z hz
    rw [H _ (w.map_source hz), w.left_inv hz, field105489_pow w h hw hs harg z hz]
