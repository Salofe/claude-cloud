import OMAStatements.S_mo_432449

open MeasureTheory ProbabilityTheory Set TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_432449.main := by
  intro Z X _ _ _ _ _ _ _ _ _ _ π hπ γ _ μ
  have hZ : Nonempty Z := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := γ)
    rw [Measure.eq_zero_of_isEmpty γ] at h1
    simp at h1
  have hm : Measurable (fun z => (π z, z)) := hπ.prodMk measurable_id
  let ρ : Measure (X × Z) := γ.map (fun z => (π z, z))
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hfst : ρ.fst = μ := Measure.fst_map_prodMk measurable_id
  have hsnd : ρ.snd = γ := by
    have := Measure.snd_map_prodMk (μ := γ) (Y := fun z => z) hπ
    simpa using this
  let ν : Kernel X Z := ρ.condKernel
  have hG : MeasurableSet {p : X × Z | π p.2 = p.1} :=
    measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst
  have hρG : ρ {p : X × Z | π p.2 = p.1}ᶜ = 0 := by
    rw [Measure.map_apply hm hG.compl]
    have : (fun z => (π z, z)) ⁻¹' {p : X × Z | π p.2 = p.1}ᶜ = ∅ := by
      ext z; simp
    rw [this, measure_empty]
  have hconc : ∀ᵐ x ∂μ, ν x (π ⁻¹' {x})ᶜ = 0 := by
    have h1 := Measure.lintegral_condKernel_mem (ρ := ρ) hG.compl
    rw [hρG, hfst] at h1
    have hmeas : Measurable fun x => ρ.condKernel x {y | (x, y) ∈ {p : X × Z | π p.2 = p.1}ᶜ} :=
      Kernel.measurable_kernel_prodMk_left hG.compl
    rw [lintegral_eq_zero_iff hmeas] at h1
    filter_upwards [h1] with x hx
    have : {y | (x, y) ∈ {p : X × Z | π p.2 = p.1}ᶜ} = (π ⁻¹' {x})ᶜ := by ext y; simp
    rw [← this]; exact hx
  refine ⟨ν, inferInstance, hconc, ?_, ?_⟩
  · intro C hC
    exact ((ν.measurable_coe hC).comp hπ).ennreal_toReal
  · intro f hf
    have hFm : AEStronglyMeasurable (fun p : X × Z => f p.2) ρ := by
      have h1 : AEStronglyMeasurable f (ρ.map Prod.snd) := by
        rw [← Measure.snd]; rw [hsnd]; exact hf.1
      exact h1.comp_aemeasurable measurable_snd.aemeasurable
    have hFi : Integrable (fun p : X × Z => f p.2) ρ :=
      (integrable_map_measure hFm hm.aemeasurable).2 hf
    calc ∫ z, f z ∂γ = ∫ p, f p.2 ∂ρ := (integral_map hm.aemeasurable hFm).symm
      _ = ∫ x, ∫ y, f y ∂(ν x) ∂ρ.fst := (Measure.integral_condKernel hFi).symm
      _ = ∫ x, (∫ y in π ⁻¹' {x}, f y ∂(ν x)) ∂μ := by
        rw [hfst]
        apply integral_congr_ae
        filter_upwards [hconc] with x hx
        symm
        apply setIntegral_eq_integral_of_ae_compl_eq_zero
        have : ∀ᵐ y ∂(ν x), y ∈ π ⁻¹' {x} := ae_iff.2 hx
        filter_upwards [this] with y hy hny
        exact absurd hy hny
