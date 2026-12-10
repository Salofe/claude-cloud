import OMAStatements.S_mo_415175
import Mathlib

open OMA.S_mo_415175 in
theorem OMA.solution : type_of% @OMA.S_mo_415175.main := by
  rintro ⟨θ, hθc, hθ0, hθ⟩
  have hdc : Continuous density := by unfold density; fun_prop
  have hint : ∀ a b : ℝ, IntervalIntegrable density MeasureTheory.volume a b :=
    fun a b => hdc.intervalIntegrable a b
  set c : ℝ := ∫ u in (1 : ℝ)..2, density u with hc
  have hcpos : 0 < c := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hint 1 2)
    · intro u _
      unfold density
      positivity
    · norm_num
  have hgap : |Φ 1 - Φ 2| = c := by
    unfold Φ
    have := intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 2)
    rw [abs_sub_comm, show (1 / 2 + ∫ u in (0 : ℝ)..2, density u) -
      (1 / 2 + ∫ u in (0 : ℝ)..1, density u) = c by rw [← this, ← hc]; ring]
    exact abs_of_pos hcpos
  -- continuity of θ at 0 gives a small positive s with θ s < c
  have hev : ∀ᶠ s in nhds (0 : NNReal), ((θ s : ℝ)) < c := by
    have ht : Filter.Tendsto (fun s => (θ s : ℝ)) (nhds 0) (nhds 0) := by
      have := (NNReal.continuous_coe.comp hθc).tendsto 0
      simpa [Function.comp_def, hθ0] using this
    exact ht.eventually (gt_mem_nhds hcpos)
  obtain ⟨s, hsθ, hs⟩ : ∃ s : NNReal, (θ s : ℝ) < c ∧ s ∈ Set.Ioi 0 := by
    have h2 : ∀ᶠ s in nhdsWithin (0 : NNReal) (Set.Ioi 0), (θ s : ℝ) < c ∧ s ∈ Set.Ioi 0 :=
      (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    exact h2.exists
  have hs : 0 < s := hs
  have hsr : 0 < (s : ℝ) := hs
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hsr
  have h := hθ s hs (Real.sqrt s - s)
  have e1 : ((Real.sqrt s - s) + s) / Real.sqrt s = 1 := by
    rw [sub_add_cancel, div_self hsq.ne']
  have e2 : 2 * ((Real.sqrt s - s) + s) / Real.sqrt s = 2 := by
    rw [sub_add_cancel, mul_div_assoc, div_self hsq.ne', mul_one]
  rw [e1, e2, hgap] at h
  linarith
