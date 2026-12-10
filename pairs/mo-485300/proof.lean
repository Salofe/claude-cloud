import OMAStatements.S_mo_485300

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_485300.main := by
  intro X Y Z _ _ _
  exact ⟨Measure.measurable_dirac, Measure.measurable_join,
    fun M s hs => Measure.join_apply hs,
    fun f hf => Measure.measurable_bind' hf,
    fun f hf x => Measure.dirac_bind hf x,
    fun μ => Measure.bind_dirac,
    fun μ f g hf hg => Measure.bind_bind hf.aemeasurable hg.aemeasurable⟩
