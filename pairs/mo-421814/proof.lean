import OMAStatements.S_mo_421814

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_421814.main := by
  intro n f _ _ hprob ⟨g, hg⟩
  set ν := volume.withDensity (fun x => ENNReal.ofReal (f x)) with hν
  have h0 := hg 0
  have hmap : Measure.map (fun x : EuclideanSpace ℝ (Fin n) => inner ℝ x (0 : EuclideanSpace ℝ (Fin n))) ν
      = Measure.dirac 0 := by
    have : (fun x : EuclideanSpace ℝ (Fin n) => inner ℝ x (0 : EuclideanSpace ℝ (Fin n))) =
        fun _ => (0 : ℝ) := by
      funext x
      simp
    rw [this, Measure.map_const, measure_univ, one_smul]
  rw [hmap] at h0
  have h1 : (Measure.dirac (0 : ℝ)) {0} = 1 := by simp
  have h2 : (volume.withDensity (fun b => ENNReal.ofReal (g 0 b))) {(0 : ℝ)} = 0 :=
    withDensity_absolutelyContinuous _ _ (Real.volume_singleton)
  rw [h0, h2] at h1
  exact zero_ne_one h1
