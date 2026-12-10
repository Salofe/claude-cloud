import OMAStatements.S_mo_502111
import Mathlib

namespace OMA.Helpers

open CategoryTheory

theorem m502_part1 {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) : L.Faithful ↔ ∀ X : C, ∃ (Y : D) (f : X ⟶ R.obj Y), Mono f := by
  constructor
  · intro _ X
    exact ⟨L.obj X, adj.unit.app X, inferInstance⟩
  · intro h
    have hm : ∀ X, Mono (adj.unit.app X) := by
      intro X
      obtain ⟨Y, f, hf⟩ := h X
      have e : f = adj.unit.app X ≫ R.map ((adj.homEquiv X Y).symm f) := by
        calc f = adj.homEquiv X Y ((adj.homEquiv X Y).symm f) := (Equiv.apply_symm_apply _ _).symm
          _ = _ := Adjunction.homEquiv_unit adj _ _ _
      rw [e] at hf
      exact mono_of_mono _ (R.map ((adj.homEquiv X Y).symm f))
    exact adj.faithful_L_of_mono_unit_app

instance m502_full : TopCat.trivial.{0}.Full :=
  ⟨fun {X Y} f => ⟨(forget TopCat).map f, by ext; rfl⟩⟩

instance m502_faithful : TopCat.trivial.{0}.Faithful :=
  ⟨fun {X Y} f g h => by
    ext x
    exact congrArg (fun k => (ConcreteCategory.hom k) x) h⟩

theorem m502_not_full : ¬ (forget TopCat.{0}).Full := by
  intro hfull
  obtain ⟨g, hg⟩ := hfull.map_surjective
    (X := TopCat.trivial.obj Bool) (Y := TopCat.discrete.obj Bool) (TypeCat.ofHom (fun b : Bool => b))
  have hcont := (ConcreteCategory.hom g).continuous
  have hgx : ∀ b, (ConcreteCategory.hom g) b = b :=
    fun b => congrArg (fun (k : (forget TopCat).obj (TopCat.trivial.obj Bool) ⟶
      (forget TopCat).obj (TopCat.discrete.obj Bool)) => ConcreteCategory.hom k b) hg
  have hopen : IsOpen ((ConcreteCategory.hom g) ⁻¹' {true}) :=
    hcont.isOpen_preimage _ (isOpen_discrete _)
  have hpre : (ConcreteCategory.hom g) ⁻¹' {true} = ({true} : Set Bool) := by
    ext b; rw [Set.mem_preimage, hgx]; rfl
  rw [hpre] at hopen
  rcases (TopologicalSpace.isOpen_top_iff _).mp hopen with h | h
  · exact absurd (h ▸ Set.mem_singleton true) (Set.notMem_empty _)
  · have : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false
    simp at this

end OMA.Helpers

open CategoryTheory OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_502111.main := by
  refine ⟨fun adj _ _ => m502_part1 adj, TopCat.trivial, ⟨TopCat.adj₂⟩, ?_, inferInstance,
    inferInstance, m502_not_full⟩
  infer_instance
