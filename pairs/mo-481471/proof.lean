import OMAStatements.S_mo_481471
import Mathlib

/-! The family is constant: stopping times are the constant `1` and integrands the constants `a`.
The increment `B 1 - B 0` has law `N(0, 1)`, which is absolutely continuous, so it is almost surely
nonzero; then `sup_a |a (B 1 - B 0)| = ∞` almost surely and the expectation is infinite. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

open OMA.S_mo_481471 in
theorem OMA.solution : type_of% @OMA.S_mo_481471.main := by
  intro Ω m P _ B F hB
  refine ⟨fun a => ?_, fun a => ?_, fun a ω => le_rfl, fun ω => continuous_const,
    fun ω => continuous_fst, fun a => ⟨|a|, fun _ _ => le_rfl⟩, ?_⟩
  · exact isStoppingTime_const F (1 : ℝ≥0)
  · intro t
    exact measurable_const
  · have hlaw := hB.hasLaw_sub 1 0
    have hv : nndist ((1 : ℝ≥0) : ℝ) ((0 : ℝ≥0) : ℝ) ≠ 0 := by
      simp
    have hzero : P ((B 1 - B 0) ⁻¹' {0}) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
        hlaw.map_eq]
      exact gaussianReal_absolutelyContinuous 0 hv (Real.volume_singleton)
    have hae : ∀ᵐ ω ∂P, B 1 ω - B 0 ω ≠ 0 := by
      rw [ae_iff]
      simpa [Set.preimage, not_not] using hzero
    have htop : ∀ᵐ ω ∂P, (⨆ a : ℝ, ENNReal.ofReal |terminal B a ω|) = ⊤ := by
      filter_upwards [hae] with ω hω
      rw [iSup_eq_top]
      intro b hb
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hb.ne
      refine ⟨(N : ℝ) / |B 1 ω - B 0 ω|, ?_⟩
      have hpos : 0 < |B 1 ω - B 0 ω| := abs_pos.mpr hω
      have : |terminal B ((N : ℝ) / |B 1 ω - B 0 ω|) ω| = N := by
        simp only [terminal, integrand, stop]
        rw [abs_mul, abs_div, abs_abs, Nat.abs_cast]
        field_simp
      rw [this, ENNReal.ofReal_natCast]
      exact hN
    rw [lintegral_congr_ae htop, lintegral_const, measure_univ, mul_one]
