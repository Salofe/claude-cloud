import OMAStatements.S_mo_389711

/-!
Proof for mo-389711. The unit disk has area `π` and the unit-period torus has total area `1`.
An area-preserving map on the disk would send it onto a subset of the torus of area `π > 1`.
-/

open MeasureTheory Metric OMA.S_mo_389711 in
theorem OMA.solution : type_of% @OMA.S_mo_389711.main := by
  intro p ⟨f, _, _, hvol⟩
  have hball := hvol (ball 0 1) measurableSet_ball subset_rfl
  have htor : volume (Set.univ : Set Torus) = 1 := by
    rw [← Set.univ_prod_univ, Measure.volume_eq_prod, Measure.prod_prod, AddCircle.measure_univ]
    simp
  have hle : volume (f '' ball 0 1) ≤ 1 := htor ▸ measure_mono (Set.subset_univ _)
  rw [hball, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul] at hle
  have : Real.pi ≤ 1 := by
    have := (ENNReal.ofReal_le_one).1 hle
    exact this
  linarith [Real.pi_gt_three]
