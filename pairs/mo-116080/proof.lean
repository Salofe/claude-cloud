import OMAStatements.S_mo_116080

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116080.main) := by
  intro h
  obtain ⟨A, B, C, D, ⟨-, -, -, -, hB0, hB1, -, -, hC0, -, hC2, -, -, -, -, -⟩,
    ⟨-, -, -, -, hBC, -, -⟩⟩ := h 2 (by norm_num) (by norm_num) (by norm_num)
  have e1 := congrArg (fun T : Module.End ℂ OMA.S_mo_116080.V => T (OMA.S_mo_116080.e 0)) hBC
  simp only [Module.End.mul_apply, hC0, hB0, map_smul, hB1, hC2] at e1
  have e2 := congrFun e1 3
  simp [OMA.S_mo_116080.e] at e2
  norm_num at e2
