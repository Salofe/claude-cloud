import OMAStatements.S_mo_471372

namespace OMA.Helpers
open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

theorem alt471372_comm {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear ℂ C] {X Y : C} (f : X ⟶ Y) :
    (𝟙 (X ⊗ X) - (2 : ℂ)⁻¹ • (𝟙 (X ⊗ X) - (β_ X X).hom)) ≫ (f ⊗ₘ f) =
      (f ⊗ₘ f) ≫ (𝟙 (Y ⊗ Y) - (2 : ℂ)⁻¹ • (𝟙 (Y ⊗ Y) - (β_ Y Y).hom)) := by
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id, BraidedCategory.braiding_naturality]

end OMA.Helpers

open CategoryTheory CategoryTheory.Limits MonoidalCategory OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_471372.main := by
  intro C _ _ _ _ _ q hq
  have hc : ∀ {X Y : C} (f : X ⟶ Y), q X ≫ (f ⊗ₘ f) ≫ cokernel.π (q Y) = 0 := by
    intro X Y f
    rw [← Category.assoc]
    have : q X ≫ (f ⊗ₘ f) = (f ⊗ₘ f) ≫ q Y := alt471372_comm f
    rw [this, Category.assoc, cokernel.condition, Limits.comp_zero]
  let F : C ⥤ C :=
    { obj := fun X => cokernel (q X)
      map := fun {X Y} f => cokernel.desc (q X) ((f ⊗ₘ f) ≫ cokernel.π (q Y)) (hc f)
      map_id := fun X => by
        apply coequalizer.hom_ext
        simp
      map_comp := fun {X Y Z} f g => by
        apply coequalizer.hom_ext
        simp }
  refine ⟨F, fun X => cokernel.π (q X), fun X => cokernel.condition (q X),
    fun X => ⟨cokernelIsCokernel (q X)⟩, fun X Y f => ?_⟩
  simp [F]
