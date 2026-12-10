import OMAStatements.S_mo_269440

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_269440.main := by
  let u : ℝ → ℝ := fun t => if t = 1 / 2 then 1 else 0
  have hu0 : u =ᵐ[volume] fun _ => (0 : ℝ) := by
    have : {t : ℝ | u t ≠ 0} ⊆ {1 / 2} := by
      intro t ht
      by_contra h
      exact ht (if_neg h)
    exact measure_mono_null this (Real.volume_singleton)
  have hint : (∫ t in (0 : ℝ)..1, u t) = 0 := by
    rw [intervalIntegral.integral_congr_ae (hu0.mono (fun t ht _ => ht))]
    simp
  refine ⟨u, ⟨?_, fun t => ?_⟩, fun v hv => ?_, fun κ hκ => ?_, fun κ hκ => ?_⟩
  · exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  · by_cases h : t = 1 / 2
    · right; simp [u, h]
    · left; simp only [u]; rw [if_neg h]
  · rw [hint]
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t _
    rcases hv.2 t with h | h <;> rw [h] <;> norm_num
  · have : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), u t = 0 := ae_restrict_of_ae hu0
    filter_upwards [this] with t ht
    intro v hv
    rw [ht, mul_zero]
    rcases hv with h | h <;> rw [h] <;> linarith
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun h => ?_⟩
    have := h 0 (Or.inl rfl)
    simp [u] at this
    linarith
