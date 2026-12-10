import OMAStatements.S_mo_236172

theorem OMA.solution : type_of% @OMA.S_mo_236172.main := by
  rintro ⟨C, hC⟩
  set c := C 1 with hc
  set b : ℝ := 1 / (c ^ 2 + 2) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 / 2 := by
    rw [hb]; apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith [sq_nonneg c]
  have hbc : c ^ 2 * b < 1 := by
    rw [hb, mul_one_div, div_lt_one (by positivity)]; linarith
  set a : ℝ := Real.sqrt (1 - b ^ 2) with ha
  have ha2 : a ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by nlinarith)
  have hab : Real.sqrt (a ^ 2 + b ^ 2) = 1 := by rw [ha2]; simp
  have h := hC a b ha0 hb0
  rw [hab, ← hc] at h
  have hl : 0 ≤ Real.sqrt (2 * (a + b)) := Real.sqrt_nonneg _
  have hsq := pow_le_pow_left₀ hl h 2
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)] at hsq
  nlinarith [mul_pos ha0 hb0, mul_lt_mul_of_pos_left hbc ha0]
