import OMAStatements.S_mo_497559

open Filter Topology OMA.S_mo_497559 in
theorem OMA.solution : type_of% @OMA.S_mo_497559.main := by
  have h2 : ∀ t, Real.sin (t / 2) = 0 → Tendsto (fun k => fejer k t) atTop atTop := by
    intro t ht
    have : (fun k => fejer k t) = fun k : ℕ => (k : ℝ) := by
      funext k; simp [fejer, ht]
    rw [this]
    exact tendsto_natCast_atTop_atTop
  refine ⟨fun t ht => ?_, h2, ?_⟩
  · have hs2 : 0 < Real.sin (t / 2) ^ 2 := by positivity
    have hb : ∀ k : ℕ, 0 ≤ fejer k t ∧ fejer k t ≤ (1 / Real.sin (t / 2) ^ 2) / k := by
      intro k
      simp only [fejer, if_neg ht]
      constructor
      · positivity
      · rw [div_pow]
        have hsin : Real.sin ((k : ℝ) * t / 2) ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one]; exact Real.abs_sin_le_one _
        calc 1 / (k : ℝ) * (Real.sin ((k : ℝ) * t / 2) ^ 2 / Real.sin (t / 2) ^ 2)
            ≤ 1 / (k : ℝ) * (1 / Real.sin (t / 2) ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsin hs2.le) (by positivity)
          _ = (1 / Real.sin (t / 2) ^ 2) / k := by ring
    apply squeeze_zero (fun k => (hb k).1) (fun k => (hb k).2)
    exact tendsto_const_div_atTop_nhds_zero_nat _
  · rintro ⟨F, hF⟩
    have hA := h2 0 (by simp)
    exact not_tendsto_nhds_of_tendsto_atTop hA _ (hF 0)
