import OMAStatements.S_mo_208354

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208354.main) := by
  intro h
  have hmem : (MvPolynomial.X 0 : OMA.S_mo_208354.P) ∈ (OMA.S_mo_208354.degreeOne : Set OMA.S_mo_208354.P) :=
    Algebra.subset_adjoin (Or.inl rfl)
  rw [← h] at hmem
  have := hmem ![0, 1, 0]
  simp only [OMA.S_mo_208354.coadjoint] at this
  simp [MvPolynomial.pderiv_X] at this
