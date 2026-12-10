import OMAStatements.S_mo_413591

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_413591.main := by
  intro C D _ _ fStar fSharp adj ι
  exact adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
