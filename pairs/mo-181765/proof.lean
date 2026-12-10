import OMAStatements.S_mo_181765

theorem OMA.solution : type_of% @OMA.S_mo_181765.main := by
  intro E _ _ L w a ha v
  constructor
  · rintro h y ⟨x, hx, rfl⟩
    have h1 := h x hx
    rw [smul_add] at h1
    have h2 : v (a • x) = a • w x := add_left_cancel h1
    simp only [smul_smul, inv_mul_cancel₀ ha, one_smul]
    exact h2
  · intro h x hx
    have h1 := h (a • x) ⟨x, hx, rfl⟩
    simp only [smul_smul, inv_mul_cancel₀ ha, one_smul] at h1
    rw [h1, smul_add]
