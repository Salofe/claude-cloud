import OMAStatements.S_mo_357167

theorem OMA.solution : type_of% @OMA.S_mo_357167.main := by
  intro R _ d A hdd hdA
  have hD : ∀ x : R, d (d x + A * x) + A * (d x + A * x) = (d A + A * A) * x := by
    intro x
    rw [map_add, hdd, hdA, zero_add, mul_add, add_mul, ← mul_assoc]
    abel
  refine ⟨hD, ⟨fun h => ?_, fun h x => ?_⟩⟩
  · have := (hD 1).symm.trans (h 1)
    simpa using this
  · show d (d x + A * x) + A * (d x + A * x) = 0
    rw [hD, h, zero_mul]
