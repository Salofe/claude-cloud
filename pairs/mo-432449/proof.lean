import OMAStatements.S_mo_432449

open MeasureTheory ProbabilityTheory Set TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_432449.main := by
  intro Z X _ _ _ _ _ _ _ _ _ _ π hπ γ _ μ
  have hne : Nonempty Z := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := measure_univ (μ := γ)
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at this
    exact zero_ne_one this
  let ν : Kernel X Z := condDistrib (id : Z → Z) π γ
  have hcp : μ ⊗ₘ ν = γ.map (fun z => (π z, z)) :=
    compProd_map_condDistrib (μ := γ) (X := π) (Y := id) aemeasurable_id
  have hg : Measurable (fun z => (π z, z)) := hπ.prodMk measurable_id
  have hmeas : MeasurableSet {p : X × Z | π p.2 = p.1} :=
    measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst
  have hae2 : ∀ᵐ p ∂(μ ⊗ₘ ν), π p.2 = p.1 := by
    rw [hcp, ae_map_iff hg.aemeasurable hmeas]
    exact Filter.Eventually.of_forall (fun z => rfl)
  have hfib : ∀ᵐ x ∂μ, ∀ᵐ z ∂(ν x), π z = x := Measure.ae_ae_of_ae_compProd hae2
  refine ⟨ν, inferInstance, ?_, fun C hC => ((ν.measurable_coe hC).comp hπ).ennreal_toReal,
    fun f hf => ?_⟩
  · filter_upwards [hfib] with x hx
    rw [ae_iff] at hx
    exact hx
  · have hF : AEStronglyMeasurable (fun p : X × Z => f p.2) (γ.map fun z => (π z, z)) :=
      hf.1.comp_snd_map_prodMk π
    have hint : Integrable (fun p : X × Z => f p.2) (μ ⊗ₘ ν) := by
      rw [hcp, integrable_map_measure hF hg.aemeasurable]
      exact hf
    calc ∫ z, f z ∂γ = ∫ p, f p.2 ∂(γ.map fun z => (π z, z)) := by
          rw [integral_map hg.aemeasurable hF]
      _ = ∫ p, f p.2 ∂(μ ⊗ₘ ν) := by rw [hcp]
      _ = ∫ x, ∫ y, f y ∂(ν x) ∂μ := Measure.integral_compProd hint
      _ = ∫ x, (∫ y in π ⁻¹' {x}, f y ∂ν x) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hfib] with x hx
          rw [Measure.restrict_eq_self_of_ae_mem (by simpa using hx)]
