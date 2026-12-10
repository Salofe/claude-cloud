import OMAStatements.S_mo_142818

theorem OMA.solution : type_of% @OMA.S_mo_142818.main := by
  refine ⟨9 / 2, 6, by norm_num, by norm_num, ?_⟩
  rintro x ⟨h1, h2⟩ ⟨s, hs, hs2⟩
  have a1 : 0 < x - 9 / 2 := by linarith
  have a2 : 0 < 6 - x := by linarith
  have a3 : 0 < (x - 9 / 2) * (6 - x) := mul_pos a1 a2
  have a4 : 0 < (x - 9 / 2) * (6 - x) * (x + 21 / 2) := mul_pos a3 (by linarith)
  nlinarith [sq_nonneg s]
