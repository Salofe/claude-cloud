import OMAStatements.S_mo_334712

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_334712.main := by
  intro C _ _ _
  have : HasBinaryProducts C := hasBinaryProducts_of_hasTerminal_and_pullbacks C
  have : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  letI m : CartesianMonoidalCategory C := CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory C := BraidedCategory.ofCartesianMonoidalCategory
  exact ⟨m, ⟨CartesianMonoidalCategory.toSymmetricCategory⟩⟩
