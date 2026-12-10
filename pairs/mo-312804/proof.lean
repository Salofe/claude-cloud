import OMAStatements.S_mo_312804

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_312804.main := by
  intro C _ _ _
  refine ⟨?_, ?_⟩
  · refine ⟨fun X => ⟨⟨⟨Under.homMk X.hom (by simp)⟩, fun f => ?_⟩⟩,
      fun X => ⟨⟨⟨Under.homMk (terminal.from X.right) (by
        apply terminal.hom_ext)⟩, fun f => ?_⟩⟩⟩
    · ext
      have := Under.w f
      simp only [Under.mk_hom, Category.id_comp] at this
      simp [this]
    · ext
      apply terminal.hom_ext
  · refine ⟨fun X => {
      toFun := fun u => coprod.inr ≫ u.right
      invFun := fun h => Under.homMk (coprod.desc X.hom h) (by exact coprod.inl_desc _ _)
      left_inv := fun u => by
        ext
        apply coprod.hom_ext
        · have := Under.w u
          simp only [Under.mk_hom] at this
          simp only [Under.homMk_right]
          rw [coprod.inl_desc, this]
        · simp only [Under.homMk_right]
          rw [coprod.inr_desc]
      right_inv := fun h => by
        simp only [Under.homMk_right]
        exact coprod.inr_desc _ _ }, ?_⟩
    intro X Y f u
    simp
