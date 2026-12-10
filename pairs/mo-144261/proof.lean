import OMAStatements.S_mo_144261

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_144261.main := by
  intro X _ μ ψ hψ
  let ρ : X → ENNReal := fun x => ENNReal.ofReal (‖ψ x‖ ^ 2)
  have hρ : Measurable ρ := by
    apply ENNReal.measurable_ofReal.comp
    exact ((Lp.stronglyMeasurable ψ).measurable.norm).pow_const 2
  refine ⟨μ.withDensity ρ, ⟨⟨?_⟩, fun s hs => withDensity_apply _ hs⟩, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hE : eLpNorm ψ 2 μ = 1 := by
      have h1 := Lp.norm_def ψ
      rw [hψ] at h1
      exact (ENNReal.toReal_eq_one_iff _).mp h1.symm
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hE
    have hint : ∫⁻ x, ρ x ∂μ = ∫⁻ x, ‖(ψ : X → ℂ) x‖ₑ ^ (ENNReal.toReal 2) ∂μ := by
      apply lintegral_congr
      intro x
      simp only [ρ, ENNReal.toReal_ofNat]
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      norm_cast
    rw [hint]
    set I := ∫⁻ x, ‖(ψ : X → ℂ) x‖ₑ ^ (ENNReal.toReal 2) ∂μ
    have : I = (I ^ (1 / ENNReal.toReal 2)) ^ (ENNReal.toReal 2) := by
      rw [← ENNReal.rpow_mul]
      norm_num
    rw [this, hE, ENNReal.one_rpow]
  · rintro ν ⟨_, hν⟩
    ext s hs
    rw [hν s hs, withDensity_apply _ hs]
