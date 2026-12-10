import OMAStatements.S_mo_301839

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_301839.main := by
  rintro ⟨U, a, b, hU, h0, ha, hb, hne, hrel⟩
  have hUn : U ∈ 𝓝 (0 : ℂ × ℂ) := hU.mem_nhds h0
  have haC : ContinuousAt a 0 := ha.continuousAt hUn
  have hbC : ContinuousAt b 0 := hb.continuousAt hUn
  rcases hne with hne | hne
  · -- along the second axis, `a` vanishes
    have hev : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), a p ≠ 0 ∧ p ∈ U :=
      (haC.eventually_ne hne).and hUn
    have ht : Tendsto (fun t : ℂ => ((0 : ℂ), t)) (𝓝[≠] 0) (𝓝 (0 : ℂ × ℂ)) := by
      have : Tendsto (fun t : ℂ => ((0 : ℂ), t)) (𝓝 0) (𝓝 ((0 : ℂ), (0 : ℂ))) :=
        (continuous_const.prodMk continuous_id).tendsto 0
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨hat, htU⟩, ht0⟩ := ((ht.eventually hev).and self_mem_nhdsWithin).exists
    have hp : ((0 : ℂ), t) ≠ 0 := by
      intro h; exact ht0 (congrArg Prod.snd h)
    have := hrel _ htU hp
    simp only [mul_zero] at this
    exact hat (by
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h ht0)
  · have hev : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), b p ≠ 0 ∧ p ∈ U :=
      (hbC.eventually_ne hne).and hUn
    have ht : Tendsto (fun t : ℂ => (t, (0 : ℂ))) (𝓝[≠] 0) (𝓝 (0 : ℂ × ℂ)) := by
      have : Tendsto (fun t : ℂ => (t, (0 : ℂ))) (𝓝 0) (𝓝 ((0 : ℂ), (0 : ℂ))) :=
        (continuous_id.prodMk continuous_const).tendsto 0
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨hbt, htU⟩, ht0⟩ := ((ht.eventually hev).and self_mem_nhdsWithin).exists
    have hp : (t, (0 : ℂ)) ≠ 0 := by
      intro h; exact ht0 (congrArg Prod.fst h)
    have := hrel _ htU hp
    simp only [mul_zero] at this
    exact hbt (by
      rcases mul_eq_zero.mp this.symm with h | h
      · exact h
      · exact absurd h ht0)
