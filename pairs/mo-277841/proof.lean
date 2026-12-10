import OMAStatements.S_mo_277841

open MeasureTheory Filter Asymptotics Topology in
theorem OMA.solution : type_of% @OMA.S_mo_277841.main := by
  let U0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let U1 : Measure ℝ := volume.restrict (Set.Icc (1 : ℝ) 2)
  let P : ℝ → Measure ℝ := fun t => if t = 0 then U0 else U1
  have hP0 : P 0 = U0 := by simp [P]
  have hPt : ∀ t, t ≠ 0 → P t = U1 := fun t ht => by simp [P, ht]
  have hU0 : U0 (Set.Icc 0 (1 / 2)) = ENNReal.ofReal (1 / 2) := by
    simp only [U0]
    rw [Measure.restrict_apply measurableSet_Icc, Set.Icc_inter_Icc]
    rw [Real.volume_Icc]; norm_num
  have hU1 : U1 (Set.Icc 0 (1 / 2)) = 0 := by
    simp only [U1]
    rw [Measure.restrict_apply measurableSet_Icc, Set.Icc_inter_Icc]
    rw [Real.volume_Icc]; norm_num
  have hne : U1 ≠ U0 := by
    intro h
    have := hU1
    rw [h, hU0] at this
    norm_num at this
  refine ⟨P, fun t => ?_, ?_, fun D hD0 hD1 => ?_⟩
  · by_cases ht : t = 0
    · rw [ht, hP0]
      refine ⟨⟨by simp [U0]⟩, Measure.absolutelyContinuous_of_le Measure.restrict_le_self, ?_⟩
      simp only [U0]
      rw [Measure.restrict_apply measurableSet_Icc.compl]
      apply measure_mono_null _ (measure_empty (μ := volume))
      intro x ⟨h1, h2⟩
      exact h1 ⟨h2.1, by linarith [h2.2]⟩
    · rw [hPt t ht]
      refine ⟨⟨by simp [U1]; norm_num⟩, Measure.absolutelyContinuous_of_le Measure.restrict_le_self, ?_⟩
      simp only [U1]
      rw [Measure.restrict_apply measurableSet_Icc.compl]
      apply measure_mono_null _ (measure_empty (μ := volume))
      intro x ⟨h1, h2⟩
      exact h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩
  · rw [hPt 1 one_ne_zero, hP0]; exact hne
  · set c := D (P 1) (P 0) with hc
    have hf : ∀ t, t ≠ 0 → D (P t) (P 0) = c := by
      intro t ht; rw [hc, hPt t ht, hPt 1 one_ne_zero]
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), D (P t) (P 0) = c :=
      eventually_nhdsWithin_of_forall (fun t ht => hf t ht)
    refine ⟨fun hcont => ?_, fun ⟨a, b, hlo⟩ => ?_⟩
    · have h1 : Tendsto (fun t => D (P t) (P 0)) (𝓝[≠] 0) (𝓝 (D (P 0) (P 0))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun t => D (P t) (P 0)) (𝓝[≠] 0) (𝓝 c) :=
        tendsto_const_nhds.congr' (EventuallyEq.symm hev)
      exact hD1 (tendsto_nhds_unique h2 h1 ▸ hD0)
    · have hsq : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow 2).tendsto (0 : ℝ)
      have h0 := (hlo.trans_tendsto hsq).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      have hlim : Tendsto (fun t : ℝ => D (P t) (P 0) - D (P 0) (P 0) - (a * t + b * t ^ 2))
          (𝓝[≠] 0) (𝓝 (c - 0 - (a * 0 + b * 0 ^ 2))) := by
        apply Tendsto.sub (Tendsto.sub (tendsto_const_nhds.congr' (EventuallyEq.symm hev)) _) _
        · rw [hD0]; exact tendsto_const_nhds
        · apply Tendsto.mono_left _ nhdsWithin_le_nhds
          exact ((continuous_const.mul continuous_id).add
            (continuous_const.mul (continuous_pow 2))).tendsto' 0 _ (by simp)
      have := tendsto_nhds_unique hlim h0
      simp at this
      exact hD1 this
