import OMAStatements.S_mo_337541

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_337541.main := by
  have hmt : Measurable OMA.S_mo_337541.target := by
    unfold OMA.S_mo_337541.target
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hprob : IsProbabilityMeasure OMA.S_mo_337541.inputLaw := by
    constructor
    simp [OMA.S_mo_337541.inputLaw]
  refine ⟨hmt, hprob, fun p => ?_⟩
  have hT : ∀ A : Set ℝ, MeasurableSet A →
      OMA.S_mo_337541.inputLaw.map OMA.S_mo_337541.target A =
        volume (OMA.S_mo_337541.target ⁻¹' A ∩ Icc 0 1) := by
    intro A hA
    rw [Measure.map_apply hmt hA, OMA.S_mo_337541.inputLaw, Measure.restrict_apply (hmt hA)]
  have hP : ∀ A : Set ℝ, MeasurableSet A →
      OMA.S_mo_337541.inputLaw.map (fun x => p.eval x) A =
        volume ((fun x => p.eval x) ⁻¹' A ∩ Icc 0 1) := by
    intro A hA
    have hm : Measurable (fun x => p.eval x) := p.continuous.measurable
    rw [Measure.map_apply hm hA, OMA.S_mo_337541.inputLaw, Measure.restrict_apply (hm hA)]
  by_cases hp : p = 0
  · refine ⟨{1}, measurableSet_singleton _, ?_⟩
    rw [hT _ (measurableSet_singleton _), hP _ (measurableSet_singleton _)]
    have e1 : OMA.S_mo_337541.target ⁻¹' {1} ∩ Icc 0 1 = Icc (1 / 2) 1 := by
      ext x
      simp only [OMA.S_mo_337541.target, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Icc]
      constructor
      · rintro ⟨h1, -, h3⟩
        split_ifs at h1 with h
        · norm_num at h1
        · exact ⟨not_lt.mp h, h3⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, by linarith, h2⟩
        rw [if_neg (not_lt.mpr h1)]
    have e2 : (fun x => p.eval x) ⁻¹' {1} ∩ Icc 0 1 = ∅ := by
      ext x
      simp [hp]
    rw [e1, e2, Real.volume_Icc, measure_empty]
    norm_num
  · refine ⟨{0}, measurableSet_singleton _, ?_⟩
    rw [hT _ (measurableSet_singleton _), hP _ (measurableSet_singleton _)]
    have e1 : OMA.S_mo_337541.target ⁻¹' {0} ∩ Icc 0 1 = Ico 0 (1 / 2) := by
      ext x
      simp only [OMA.S_mo_337541.target, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Icc,
        mem_Ico]
      constructor
      · rintro ⟨h1, h2, -⟩
        split_ifs at h1 with h
        · exact ⟨h2, h⟩
        · norm_num at h1
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1, by linarith⟩
        rw [if_pos h2]
    have e2 : volume ((fun x => p.eval x) ⁻¹' {0} ∩ Icc 0 1) = 0 := by
      apply measure_mono_null inter_subset_left
      apply Set.Finite.measure_zero
      have : (fun x => p.eval x) ⁻¹' {0} = (p.rootSet ℝ : Set ℝ) := by
        ext x
        simp [Polynomial.mem_rootSet, hp]
      rw [this]
      exact Polynomial.rootSet_finite p ℝ
    rw [e1, e2, Real.volume_Ico]
    norm_num
