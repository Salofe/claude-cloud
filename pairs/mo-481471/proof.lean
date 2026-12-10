import OMAStatements.S_mo_481471
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace OMA.Helpers

theorem mo481471_sup (d : ℝ) (hd : d ≠ 0) :
    (⨆ a : ℝ, ENNReal.ofReal |a * d|) = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  refine le_iSup_of_le ((r : ℝ) / d) ?_
  rw [div_mul_cancel₀ _ hd, abs_of_nonneg (NNReal.coe_nonneg r), ENNReal.ofReal_coe_nnreal]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_481471.main := by
  intro Ω m P _ B F hB
  refine ⟨fun a => isStoppingTime_const F _, fun a => adapted_const F a, fun a ω => le_refl _,
    fun ω => continuous_const, fun ω => continuous_fst, fun a => ⟨|a|, fun t ω => le_refl _⟩, ?_⟩
  have hv : nndist ((1 : ℝ≥0) : ℝ) ((0 : ℝ≥0) : ℝ) ≠ 0 := by
    intro h
    have h2 : dist ((1 : ℝ≥0) : ℝ) ((0 : ℝ≥0) : ℝ) = 0 := by
      rw [← coe_nndist, h]; rfl
    simp [Real.dist_eq] at h2
  have hlaw := hB.toIsPreBrownianReal.hasLaw_sub 1 0
  have hns := nullSingletonClass_gaussianReal (μ := 0) hv
  have hzero : P {ω | (B 1 - B 0) ω = 0} = 0 := by
    rw [hlaw.measure_eq (p := fun x => x = 0) (measurableSet_singleton 0)]
    exact hns.measure_singleton 0
  have hae : ∀ᵐ ω ∂P, B 1 ω - B 0 ω ≠ 0 := by
    rw [ae_iff]
    simpa using hzero
  have hfun : (fun ω => ⨆ a : ℝ, ENNReal.ofReal |OMA.S_mo_481471.terminal B a ω|) =ᵐ[P]
      fun _ => (⊤ : ℝ≥0∞) := by
    filter_upwards [hae] with ω hω
    exact mo481471_sup _ hω
  rw [lintegral_congr_ae hfun, lintegral_const, measure_univ, mul_one]
