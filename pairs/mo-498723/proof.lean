import OMAStatements.S_mo_498723

/-! Proof for MO 498723: `x = zero` gives neither `strict x zero` nor `strict zero x` by
irreflexivity, and `x ≠ zero` gives one of them by the trichotomy hypothesis. -/

theorem OMA.solution : type_of% @OMA.S_mo_498723.main := by
  intro R zero strict hirr htri
  ext x
  simp only [Set.mem_setOf_eq, not_not]
  constructor
  · rintro rfl
    exact ⟨hirr _, hirr _⟩
  · rintro ⟨h1, h2⟩
    by_contra hx
    rcases htri x hx with h | h
    · exact h2 h
    · exact h1 h
