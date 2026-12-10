import OMAStatements.S_mo_23884

theorem OMA.solution : type_of% @OMA.S_mo_23884.main := by
  intro P L _ _ W F hF R D
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    apply sInf_le_sInf
    rintro z ⟨w, hyw, rfl⟩
    exact ⟨w, hxy.trans hyw, rfl⟩
  · intro x
    exact sInf_le ⟨x, Relation.ReflTransGen.refl, rfl⟩
  · intro G hG hW hGF x
    apply le_sInf
    rintro z ⟨y, hxy, rfl⟩
    have : G x ≤ G y := by
      induction hxy with
      | refl => exact le_rfl
      | tail _ hstep ih =>
        rcases hstep with h | h
        · exact ih.trans (hG h)
        · exact ih.trans (hW _ _ h).ge
    exact this.trans (hGF y)
