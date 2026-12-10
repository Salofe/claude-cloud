import OMAStatements.S_mo_409392

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_409392.main := by
  intro X Y V F μ ν hprob probe u hμ hν hA f
  classical
  choose sr hsr using hν
  choose A hAm hAeq using hA
  have hf : ∀ r, f r = sr r := by
    intro r
    show ∫ s, s ∂(ν (F (probe r)) (u r)) = sr r
    rw [hsr r, integral_dirac]
  have hpre : ∀ t, f ⁻¹' Iic t = A t := by
    intro t
    ext r
    have h := hAeq t (probe r) (u r)
    rw [hsr r, hμ r, Measure.dirac_apply' _ measurableSet_Iic,
      Measure.dirac_apply' _ (hAm t)] at h
    simp only [mem_preimage, mem_Iic, hf r]
    by_cases h1 : sr r ≤ t <;> by_cases h2 : r ∈ A t
    · exact iff_of_true h1 h2
    · simp [Set.indicator_apply, h1, h2] at h
    · simp [Set.indicator_apply, h1, h2] at h
    · exact iff_of_false h1 h2
  have hfm : Measurable f := measurable_of_Iic (fun t => by rw [hpre t]; exact hAm t)
  refine ⟨hfm, ?_, ?_⟩
  · intro x v
    apply Measure.ext_of_Iic
    intro t
    rw [Measure.map_apply hfm measurableSet_Iic, hpre t, hAeq t x v]
  · intro g _ hg r
    have key : ∀ t : ℝ, (sr r ≤ t ↔ g r ≤ (t : WithTop ℝ)) := by
      intro t
      have h := hg (probe r) (u r) t
      rw [hsr r, hμ r, Measure.dirac_apply, Measure.dirac_apply] at h
      by_cases h1 : sr r ≤ t <;> by_cases h2 : g r ≤ (t : WithTop ℝ)
      · exact iff_of_true h1 h2
      · simp [Set.indicator_apply, h1, h2] at h
      · simp [Set.indicator_apply, h1, h2] at h
      · exact iff_of_false h1 h2
    rw [hf r]
    cases hgr : g r with
    | top =>
      have := (key (sr r)).1 le_rfl
      rw [hgr] at this
      exact absurd this (by simp)
    | coe c =>
      have h1 := (key c).2 (by rw [hgr])
      have h2 := (key (sr r)).1 le_rfl
      rw [hgr, WithTop.coe_le_coe] at h2
      rw [le_antisymm h2 h1]
