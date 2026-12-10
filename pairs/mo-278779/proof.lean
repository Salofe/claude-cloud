import OMAStatements.S_mo_278779

theorem OMA.solution : type_of% @OMA.S_mo_278779.main := by
  refine ⟨fun E _ _ x y a h => h a, ?_⟩
  intro a ha
  refine ⟨((1 : ℝ), (0 : ℝ)), (a⁻¹, 2 * a⁻¹), ?_, ?_⟩
  · have e1 : ((1 : ℝ), (0 : ℝ)) - a • (a⁻¹, 2 * a⁻¹) = ((0 : ℝ), (-2 : ℝ)) := by
      ext <;> simp <;> field_simp <;> ring
    have e2 : ((1 : ℝ), (0 : ℝ)) + a • (a⁻¹, 2 * a⁻¹) = ((2 : ℝ), (2 : ℝ)) := by
      ext <;> simp <;> field_simp <;> ring
    rw [e1, e2, Prod.norm_def, Prod.norm_def]
    norm_num
  · intro h
    have h1 := h (a / 2)
    have e1 : ((1 : ℝ), (0 : ℝ)) - (a / 2) • (a⁻¹, 2 * a⁻¹) = ((1 / 2 : ℝ), (-1 : ℝ)) := by
      ext <;> simp <;> field_simp <;> ring
    have e2 : ((1 : ℝ), (0 : ℝ)) + (a / 2) • (a⁻¹, 2 * a⁻¹) = ((3 / 2 : ℝ), (1 : ℝ)) := by
      ext <;> simp <;> field_simp <;> ring
    rw [e1, e2, Prod.norm_def, Prod.norm_def] at h1
    norm_num at h1
