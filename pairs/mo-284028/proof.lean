import OMAStatements.S_mo_284028

open OMA.S_mo_284028 in
theorem OMA.solution : type_of% @OMA.S_mo_284028.main := by
  refine ⟨⟨![0, 0, 1], by decide, by decide, by decide⟩, fun m h0 h1 h3 => ?_, ?_, ?_⟩
  · simp only [ord, ray, Fin.sum_univ_three] at h0 h1 h3 ⊢
    simp at h0 h1 h3 ⊢
    have h2 : m 2 = 1 := by linarith
    rw [h0, h1, h2]
    norm_num
  · funext i
    fin_cases i <;> decide
  · intro c hc
    simp only [charts, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![0, 3, 0], by decide⟩
    · exact ⟨![3, 0, 0], by decide⟩
    · exact ⟨![0, 0, 2], by decide⟩
    · exact ⟨![0, 1, 1], by decide⟩
    · exact ⟨![1, 0, 1], by decide⟩
