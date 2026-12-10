import OMAStatements.S_mo_495734

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_495734.main := by
  intro Ω E mΩ _ _ _ μ _ ℱ X hX hmarkov s t hst
  have hXm : ∀ u, Measurable (X u) := fun u => (hX u).mono (ℱ.le u) le_rfl
  refine ⟨condDistrib (X t) (X s) μ, inferInstance, fun f hf ⟨C, hC⟩ => ?_⟩
  have hint : Integrable (fun ω => f (X t ω)) μ := by
    refine Integrable.of_bound (hf.comp (hXm t)).aestronglyMeasurable C ?_
    exact Filter.Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hC _)
  refine (hmarkov s t hst f hf ⟨C, hC⟩).trans ?_
  exact condExp_ae_eq_integral_condDistrib (hXm s) (hXm t).aemeasurable hf.stronglyMeasurable hint
