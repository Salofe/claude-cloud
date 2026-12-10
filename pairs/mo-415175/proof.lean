import OMAStatements.S_mo_415175
import Mathlib

/-! For every `s > 0`, the choice `x = √s - s` makes the two arguments `1` and `2`, so the
difference is `Φ 2 - Φ 1 = ∫₁² density > 0`, a fixed positive number. A bound `θ s` tending to
`θ 0 = 0` cannot dominate it. -/

open OMA.S_mo_415175
open scoped NNReal

namespace OMA.Helpers

theorem density_cont415175 : Continuous density := by
  unfold density
  fun_prop

theorem gap_pos415175 : 0 < Φ 2 - Φ 1 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable density MeasureTheory.volume a b :=
    fun a b => density_cont415175.intervalIntegrable a b
  have e : Φ 2 - Φ 1 = ∫ u in (1 : ℝ)..2, density u := by
    unfold Φ
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left (hi 0 2) (hi 0 1)]
  rw [e]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi 1 2) (fun u _ => ?_) (by norm_num)
  unfold density
  positivity

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_415175.main := by
  rintro ⟨θ, hθ, hθ0, hb⟩
  have hδ := OMA.Helpers.gap_pos415175
  have hc : ContinuousAt (fun s : ℝ≥0 => (θ s : ℝ)) 0 :=
    (NNReal.continuous_coe.comp hθ).continuousAt
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.mp hc (Φ 2 - Φ 1) hδ
  set s : ℝ≥0 := ⟨η / 2, by positivity⟩ with hs
  have hsv : (s : ℝ) = η / 2 := rfl
  have hspos : (0 : ℝ) < s := by rw [hsv]; positivity
  have hds : dist s 0 < η := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, hsv, abs_of_pos (by positivity)]; linarith
  have hθs := hη' hds
  simp only [hθ0, NNReal.coe_zero, Real.dist_eq, sub_zero] at hθs
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hspos
  have key := hb s (by exact_mod_cast hspos) (Real.sqrt s - s)
  have e1 : ((Real.sqrt s - s) + s) / Real.sqrt s = 1 := by
    rw [sub_add_cancel, div_self hsq.ne']
  have e2 : 2 * ((Real.sqrt s - s) + s) / Real.sqrt s = 2 := by
    rw [sub_add_cancel, mul_div_assoc, div_self hsq.ne', mul_one]
  rw [e1, e2, abs_sub_comm, abs_of_pos hδ] at key
  have : (θ s : ℝ) < Φ 2 - Φ 1 := lt_of_abs_lt hθs
  linarith
