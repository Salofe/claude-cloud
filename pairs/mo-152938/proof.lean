import OMAStatements.S_mo_152938

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_152938.main := by
  refine ⟨fun y => y⁻¹, ?_, ?_, ?_, ?_⟩
  · apply ContDiffOn.mono (contDiffOn_inv ℝ)
    intro y hy
    simp only [mem_compl_iff, mem_singleton_iff]
    exact ne_of_gt hy.1
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  · intro H hH x hx
    have hx0 : 0 < x := hx.1
    refine ⟨min (x / 2) (H * x / 8), lt_min (by linarith) (by positivity), ?_⟩
    intro r hr hrd
    have hr1 : r < x / 2 := lt_of_lt_of_le hrd (min_le_left _ _)
    have hr2 : r < H * x / 8 := lt_of_lt_of_le hrd (min_le_right _ _)
    have hbound : ∀ y ∈ Metric.ball x r ∩ Ioo (0 : ℝ) 1,
        ENNReal.ofReal ‖y⁻¹‖ ≤ ENNReal.ofReal (2 / x) := by
      intro y hy
      apply ENNReal.ofReal_le_ofReal
      have hyx : |y - x| < r := by
        have := hy.1
        rwa [Metric.mem_ball, Real.dist_eq] at this
      have hy2 : x / 2 < y := by
        have := neg_abs_le (y - x)
        linarith
      have hy0 : 0 < y := by linarith
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos hy0]
      rw [inv_eq_one_div, div_le_div_iff₀ hy0 hx0]
      linarith
    calc (∫⁻ y in Metric.ball x r ∩ Ioo 0 1, ENNReal.ofReal ‖y⁻¹‖)
        ≤ ∫⁻ y in Metric.ball x r ∩ Ioo 0 1, ENNReal.ofReal (2 / x) :=
          setLIntegral_mono' (Metric.isOpen_ball.measurableSet.inter measurableSet_Ioo) hbound
      _ = ENNReal.ofReal (2 / x) * volume (Metric.ball x r ∩ Ioo 0 1) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2 / x) * volume (Metric.ball x r) := by
          gcongr
          exact inter_subset_left
      _ = ENNReal.ofReal (2 / x * (2 * r)) := by
          rw [Real.volume_ball, ← ENNReal.ofReal_mul (by positivity)]
      _ < ENNReal.ofReal H := by
          rw [ENNReal.ofReal_lt_ofReal_iff hH]
          have : 2 / x * (2 * r) = 4 * r / x := by ring
          rw [this, div_lt_iff₀ hx0]
          nlinarith
  · have hni : ¬ IntegrableOn (fun y : ℝ => y⁻¹) (Ioo 0 1) := by
      intro h
      have h2 : IntegrableOn (fun y : ℝ => y⁻¹) (Ioc 0 1) :=
        (integrableOn_Ioc_iff_integrableOn_Ioo).mpr h
      have h3 : IntervalIntegrable (fun y : ℝ => y⁻¹) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h2
      rcases intervalIntegrable_inv_iff.mp h3 with h4 | h4
      · norm_num at h4
      · apply h4
        simp
    by_contra hfin
    apply hni
    refine ⟨(measurable_inv.aestronglyMeasurable), ?_⟩
    rw [HasFiniteIntegral]
    simp only [← ofReal_norm]
    exact lt_top_iff_ne_top.mpr hfin
