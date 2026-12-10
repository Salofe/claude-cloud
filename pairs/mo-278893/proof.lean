import OMAStatements.S_mo_278893

theorem OMA.solution : type_of% @OMA.S_mo_278893.main := by
  refine ⟨_, _, _, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro ε hε
    refine ⟨⟨ε, hε, fun x y h => lt_of_le_of_lt (min_le_left _ _) h⟩,
      ⟨min ε 1, lt_min hε one_pos, fun x y h => ?_⟩⟩
    have h1 : min |x - y| 1 < 1 := lt_of_lt_of_le h (min_le_right _ _)
    have h2 : |x - y| < 1 := by
      by_contra hc
      push Not at hc
      rw [min_eq_right hc] at h1
      exact lt_irrefl _ h1
    rw [min_eq_left h2.le] at h
    exact lt_of_lt_of_le h (min_le_left _ _)
  · intro x y
    rw [show x / 2 - y / 2 = (1 / 2) * (x - y) by ring, abs_mul]
    norm_num
  · rintro ⟨c, -, hc1, h⟩
    have := h 0 2
    norm_num at this
    linarith
