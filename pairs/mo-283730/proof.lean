import OMAStatements.S_mo_283730

theorem OMA.solution : type_of% @OMA.S_mo_283730.main := by
  refine ⟨fun {E} _ _ S hS c a b p hp hmax => ⟨fun _ x hx _ => hmax x hx, fun hb x hx hax => ?_⟩, ?_⟩
  · have hpos : 0 < a p - a x := by linarith
    refine ⟨(b - a x) / (a p - a x), div_nonneg (by linarith) hpos.le,
      (div_le_one hpos).mpr (by linarith), ?_⟩
    set t := (b - a x) / (a p - a x) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    refine ⟨hS hx hp (by linarith) ht0 (by ring), ?_, ?_⟩
    · simp only [map_add, map_smul, smul_eq_mul]
      rw [ht]
      field_simp
      ring
    · simp only [map_add, map_smul, smul_eq_mul]
      have := hmax x hx
      nlinarith
  · dsimp only
    refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, fun x hx => ?_, by norm_num,
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, fun x hx => ?_,
      ⟨(1, 0), ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hx
      linarith
    · nlinarith [sq_nonneg (x.1 - x.2)]
