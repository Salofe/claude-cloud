import OMAStatements.S_mo_224658

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_224658.main := by
  intro C D _ _ R f g e
  refine ⟨fun a => e ≪≫ R.mapIso a ≪≫ e.symm, fun a => ⟨?_, ?_⟩, ?_, ?_⟩
  · simp
    rfl
  · intro b hb
    have : b.hom = e.hom ≫ R.map a.hom ≫ e.inv := by
      rw [← Category.assoc, ← hb]
      simp
    ext
    exact this
  · ext
    simp
  · intro a b
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    show e.hom ≫ R.map (a.hom ≫ b.hom) ≫ e.inv = e.hom ≫ R.map a.hom ≫ R.map b.hom ≫ e.inv
    rw [R.map_comp, Category.assoc]
