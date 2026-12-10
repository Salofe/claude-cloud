import OMAStatements.S_mo_186038

theorem OMA.solution : type_of% @OMA.S_mo_186038.main := by
  refine ⟨fun x => x.Infinite, ?_, ?_⟩
  · intro block x y hxy hout
    apply propext
    constructor
    · intro hx
      exact hx.mono hxy
    · intro hy
      by_contra hx
      have hfin : (y \ x).Finite := by
        apply (block.finite_toSet).subset
        intro n hn
        by_contra hb
        exact hn.2 ((hout n hb).mpr hn.1)
      have : y ⊆ x ∪ (y \ x) := by
        intro n hn
        by_cases h : n ∈ x
        · exact Or.inl h
        · exact Or.inr ⟨hn, h⟩
      exact hy ((Set.not_infinite.mp hx |>.union hfin).subset this)
  · intro h
    have : (∅ : Set ℕ).Infinite = (Set.univ : Set ℕ).Infinite := h ∅ Set.univ (Set.empty_subset _)
    have h2 : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
    rw [← this] at h2
    exact h2 Set.finite_empty
