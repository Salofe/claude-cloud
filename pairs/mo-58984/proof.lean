import OMAStatements.S_mo_58984

theorem OMA.solution : type_of% @OMA.S_mo_58984.main := by
  intro K Γ₀ _ _ v
  refine ⟨fun x y => ?_, ?_⟩
  · constructor
    · intro h
      by_cases hx : x = 0
      · subst hx
        rw [map_zero, le_zero_iff, Valuation.zero_iff] at h
        exact ⟨0, by simp, by simp [h]⟩
      · refine ⟨y / x, ?_, by field_simp⟩
        rw [Valuation.map_div]
        have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
        exact div_le_one_of_le₀ h zero_le
    · rintro ⟨z, hz, rfl⟩
      rw [map_mul]
      calc v x * v z ≤ v x * 1 := mul_le_mul_right hz _
        _ = v x := mul_one _
  · rintro ⟨x, y⟩ hxy
    simp only [Set.mem_ofPred_eq] at hxy ⊢
    have h1 : v (x + y) = 1 := by rw [hxy, map_one]
    rcases lt_trichotomy (v x) (v y) with h | h | h
    · right; right
      rw [Valuation.map_add_eq_of_lt_right v h] at h1
      exact ⟨h1, h1 ▸ h.le⟩
    · left
      refine ⟨h, ?_⟩
      have := Valuation.map_add v x y
      rw [h1, ← h, max_self] at this
      exact this
    · right; left
      rw [Valuation.map_add_eq_of_lt_left v h] at h1
      exact ⟨h1, h1 ▸ h.le⟩
