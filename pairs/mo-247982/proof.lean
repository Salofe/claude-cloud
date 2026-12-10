import OMAStatements.S_mo_247982

theorem OMA.solution : type_of% @OMA.S_mo_247982.main := by
  intro p hp
  by_cases h2 : p = 2
  · subst h2
    simp only [if_true]
    refine ⟨⟨⟨by norm_num, 3, by norm_num, by norm_num, by norm_num⟩, ?_⟩,
      3, by norm_num, le_refl _, by norm_num, by norm_num⟩
    rintro k ⟨hk, d, hd1, hd2, hd3⟩
    by_contra hlt
    push Not at hlt
    interval_cases k
    · interval_cases d <;> norm_num at hd3
    · interval_cases d <;> norm_num at hd3
  · simp only [h2, if_false]
    have hodd : Odd p := hp.odd_of_ne_two h2
    have h3 : 3 ≤ p := by
      have := hp.two_le; rcases hodd with ⟨r, hr⟩; omega
    have hd : 2 ∣ p + 1 := by
      rcases hodd with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
    refine ⟨⟨⟨by norm_num, 2, by norm_num, by simp; omega, by simpa using hd⟩, fun k hk => hk.1⟩,
      2, by norm_num, by norm_num, by simp; omega, by simpa using hd⟩
