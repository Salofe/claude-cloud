import OMAStatements.S_mo_264972

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_264972.main := by
  intro Ω _ μ _ T hT hd Y hm hc
  classical
  let X : ℝ → Ω → ℝ := fun t w => Y t w + if T w = t then 1 else 0
  have hae : ∀ t, X t =ᵐ[μ] Y t := by
    intro t
    filter_upwards [hd t] with w hw
    simp [X, hw]
  refine ⟨X, fun t => ?_, hae, fun n s => ?_, ?_⟩
  · exact (hm t).add (Measurable.ite (measurableSet_eq_fun hT measurable_const)
      measurable_const measurable_const)
  · apply Measure.map_congr
    have : ∀ᵐ w ∂μ, ∀ i, X (s i) w = Y (s i) w := ae_all_iff.mpr (fun i => hae (s i))
    filter_upwards [this] with w hw
    funext i
    exact hw i
  · filter_upwards [hc] with w hw hX
    set t0 := T w
    have hd : Continuous (fun t => X t w - Y t w) := hX.sub hw
    have hdt : ∀ t, X t w - Y t w = if t0 = t then 1 else 0 := fun t => by simp [X, t0]
    have h1 : Tendsto (fun t => X t w - Y t w) (𝓝[≠] t0) (𝓝 (X t0 w - Y t0 w)) :=
      hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t => X t w - Y t w) (𝓝[≠] t0) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hdt t, if_neg (Ne.symm ht)]
    have := tendsto_nhds_unique h1 h2
    rw [hdt t0, if_pos rfl] at this
    exact one_ne_zero this
