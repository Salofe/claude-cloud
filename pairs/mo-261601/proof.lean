import OMAStatements.S_mo_261601

theorem OMA.solution : type_of% @OMA.S_mo_261601.main := by
  intro τ hτ
  have hne : star τ - τ ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  dsimp only
  intro η
  simp only [OMA.S_mo_261601.pair, OMA.S_mo_261601.diagIntegral, OMA.S_mo_261601.wedge,
    OMA.S_mo_261601.z₁, OMA.S_mo_261601.z₂]
  simp [Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
  have hne' : (starRingEnd ℂ) τ - τ ≠ 0 := hne
  field_simp
  ring
