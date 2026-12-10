import OMAStatements.S_mo_284972

theorem OMA.solution : type_of% @OMA.S_mo_284972.main := by
  intro h
  have h01 := h (show (0 : ℤ) ≤ 1 by norm_num)
  have hmem : (1 : Polynomial ℂ) ∈ OMA.S_mo_284972.exactDegree 0 := by
    simp [OMA.S_mo_284972.exactDegree]
  have := h01 hmem
  simp [OMA.S_mo_284972.exactDegree] at this
