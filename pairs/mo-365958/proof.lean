import OMAStatements.S_mo_365958
import Mathlib

namespace OMA.Helpers

open MeasureTheory ProbabilityTheory

/-- The Gaussian density with its value at `y = 1` redefined (`1` at time `1`, `0` otherwise). -/
noncomputable def m365p (t y : ℝ) : ℝ :=
  if y = 1 then (if t = 1 then 1 else 0) else gaussianPDFReal 0 t.toNNReal y

theorem m365_ae (t : ℝ) : m365p t =ᵐ[volume] gaussianPDFReal 0 t.toNNReal := by
  have h : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 1 := by
    rw [ae_iff]
    simp [measure_singleton]
  filter_upwards [h] with y hy
  simp [m365p, hy]

end OMA.Helpers

open OMA.Helpers MeasureTheory ProbabilityTheory Set Filter in
theorem OMA.solution : type_of% @OMA.S_mo_365958.main := by
  refine ⟨m365p, fun t ht => ⟨fun y => ?_, ?_, fun B _ => ?_⟩, 1, one_pos, 1, one_pos, ?_⟩
  · unfold m365p
    split_ifs
    · norm_num
    · norm_num
    · exact gaussianPDFReal_nonneg _ _ _
  · exact (integrable_gaussianPDFReal 0 _).congr (m365_ae t).symm
  · have hv : t.toNNReal ≠ 0 := by simpa using ht
    rw [gaussianReal_apply_eq_integral 0 hv]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae (m365_ae t).symm)
  · have hzero : (fun x : ℝ => ∫ s in (0 : ℝ)..1, 1 / s * m365p s 1 * m365p (1 - s) (x - 1)) =
        fun _ => 0 := by
      funext x
      have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.uIoc (0 : ℝ) 1 →
          1 / s * m365p s 1 * m365p (1 - s) (x - 1) = 0 := by
        have h : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 1 := by
          rw [ae_iff]
          simp [measure_singleton]
        filter_upwards [h] with s hs _
        simp [m365p, hs]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    rw [hzero]
    have hp : m365p 1 1 = 1 := by simp [m365p]
    rw [hp]
    intro hT
    have h0 : Tendsto (fun _ : ℝ => (0 : ℝ)) (nhdsWithin 1 (Iio 1)) (nhds 0) := tendsto_const_nhds
    have := tendsto_nhds_unique hT h0
    norm_num at this
