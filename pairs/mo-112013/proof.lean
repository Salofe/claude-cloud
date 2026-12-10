import OMAStatements.S_mo_112013

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_112013.main := by
  intro C D _ _ F G e
  have key : ∀ Z : D, (∃ X : C, Nonempty (F.obj X ≅ Z)) ↔ Nonempty ((G ⋙ F).obj Z ≅ Z) := by
    intro Z
    constructor
    · rintro ⟨X, ⟨i⟩⟩
      exact ⟨F.mapIso (G.mapIso i.symm) ≪≫ F.mapIso (e.app X) ≪≫ i⟩
    · rintro ⟨i⟩
      exact ⟨G.obj Z, ⟨i⟩⟩
  refine ⟨?_, key, fun Z => not_congr (key Z)⟩
  rintro X Y ⟨i⟩
  exact ⟨(e.app X).symm ≪≫ G.mapIso i ≪≫ e.app Y⟩
