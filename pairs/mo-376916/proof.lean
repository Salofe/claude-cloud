import OMAStatements.S_mo_376916

open MeasureTheory Metric in
theorem OMA.solution : type_of% @OMA.S_mo_376916.main := by
  intro E _ _ _ _ _
  refine ⟨?_, fun hfin μ g hg hball => ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let φ : ℝ → E := fun t => t • v
    have hφc : Continuous φ := continuous_id.smul continuous_const
    have hφi : Function.Injective φ := smul_left_injective ℝ hv
    have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Icc]⟩
    refine ⟨(volume.restrict (Set.Icc (0 : ℝ) 1)).map φ,
      Measure.isProbabilityMeasure_map hφc.measurable.aemeasurable, fun x => ?_⟩
    rw [Measure.map_apply hφc.measurable (measurableSet_singleton x)]
    have hsub : (φ ⁻¹' {x}).Subsingleton := fun a ha b hb => hφi (ha.trans hb.symm)
    have h0 : volume (φ ⁻¹' {x}) = 0 := hsub.countable.measure_zero _
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans h0.le) (zero_le)
  · obtain ⟨R, f, hR, hfR, hsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) hfin
    have hdisj : Pairwise (fun m n => Disjoint (ball (f m) (1 / 2)) (ball (f n) (1 / 2))) := by
      intro m n hmn
      apply ball_disjoint_ball
      rw [dist_eq_norm]
      have := hsep hmn
      linarith
    have hsub : (⋃ n, ball (f n) (1 / 2)) ⊆ ball (0 : E) (R + 1) := by
      intro y hy
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
      rw [mem_ball, dist_eq_norm] at hn
      rw [mem_ball, dist_zero_right]
      linarith [hfR n, norm_sub_norm_le y (f n)]
    have hU : μ (⋃ n, ball (f n) (1 / 2)) = ⊤ := by
      rw [measure_iUnion hdisj (fun n => measurableSet_ball)]
      simp only [hball _ _ (by norm_num : (0 : ℝ) < 1 / 2)]
      exact ENNReal.tsum_const_eq_top_of_ne_zero (hg (1 / 2) (by norm_num)).1.ne'
    have hB := hball 0 (R + 1) (by linarith)
    have := measure_mono (μ := μ) hsub
    rw [hU, hB] at this
    exact (hg (R + 1) (by linarith)).2.ne (top_le_iff.mp this)
