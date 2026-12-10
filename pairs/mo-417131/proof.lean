import OMAStatements.S_mo_417131

theorem OMA.solution : type_of% @OMA.S_mo_417131.main := by
  rintro ⟨V, hV, hdeck, h1, hn⟩
  let h : ℝ → ℝ := fun t => (V (t, 0)).2
  have hc : Continuous h := (continuous_snd.comp hV).comp (Continuous.prodMk continuous_id continuous_const)
  have hsq : ∀ t, h t ^ 2 = 1 := by
    intro t
    have := hn (t, 0)
    rw [h1] at this
    simpa using this
  have h01 : h 1 = - h 0 := by
    have := hdeck (0, 0)
    simp only [OMA.S_mo_417131.deck, OMA.S_mo_417131.linearPart, zero_add, neg_zero] at this
    have e := congrArg Prod.snd this
    simpa [h] using e
  have hmem : (0 : ℝ) ∈ Set.uIcc (h 0) (h 1) := by
    rw [h01, Set.mem_uIcc]
    rcases le_total 0 (h 0) with hh | hh
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) hc.continuousOn hmem
  have := hsq t
  rw [ht] at this
  norm_num at this
