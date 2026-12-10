import OMAStatements.S_mo_299137

theorem OMA.solution : type_of% @OMA.S_mo_299137.main := by
  intro hinj
  have hmem : (1 : ℝ) ∈ OMA.S_mo_299137.boundaries := by
    apply Submodule.subset_span
    refine ⟨⟨fun x => (x : ℝ), continuous_subtype_val⟩, ?_⟩
    simp [OMA.S_mo_299137.v₀, OMA.S_mo_299137.v₁]
  have h : OMA.S_mo_299137.boundaries.mkQ (1 : ℝ) = OMA.S_mo_299137.boundaries.mkQ 0 := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, sub_zero]
    exact hmem
  have := hinj h
  norm_num at this
