import OMAStatements.S_mo_486723

theorem OMA.solution : type_of% @OMA.S_mo_486723.main := by
  rintro ⟨η, hη, hrz⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hη.continuousOn
  set r : ℝ := 1 / (2 * (|M| + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity)]
    have := abs_nonneg M
    linarith
  have hmem : ((r : ℂ) * 1) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0]
    exact hr1.le
  have h1 := hM _ hmem
  rw [hrz r hr0 hr1 1 (by simp)] at h1
  rw [norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at h1
  have : 1 / r = 2 * (|M| + 1) := by rw [hr]; field_simp
  rw [this] at h1
  have := le_abs_self M
  have := abs_nonneg M
  linarith
