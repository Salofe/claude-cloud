import OMAStatements.S_mo_407050

theorem OMA.solution : type_of% @OMA.S_mo_407050.main := by
  refine ⟨isCompact_univ, fun ε hε x => by simpa using hε, ?_, ?_⟩
  · have hk : LinearMap.ker OMA.S_mo_407050.dirac = ⊤ := by
      ext σ; simp [OMA.S_mo_407050.dirac]
    rw [(LinearEquiv.ofTop _ hk).finrank_eq,
      (LinearEquiv.funUnique Unit ℂ OMA.S_mo_407050.Fiber).finrank_eq, finrank_euclideanSpace_fin]
    norm_num
  · rintro ⟨σ, -, hn, h0⟩
    have : σ = 0 := by
      funext u
      cases u
      exact h0
    rw [this, norm_zero] at hn
    norm_num at hn
