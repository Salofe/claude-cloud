import OMAStatements.S_mo_437816
import Mathlib

/-! In `Ana` there is a morphism from the object with value `false` to the object with value
`true`, but none back, so it is not an isomorphism. Every morphism of a discrete category is an
isomorphism, and an equivalence reflects isomorphisms, so `Ana` is not equivalent to any discrete
hom category. -/

open CategoryTheory OMA.S_mo_437816

universe u v

namespace OMA.Helpers

def ana437816 (b : Bool) : Ana.{u} := ⟨PUnit, ⟨PUnit.unit⟩, fun _ => b, fun _ _ => le_rfl⟩

def arrow437816 : ana437816.{u} false ⟶ ana437816.{u} true := ⟨PUnit.unit, fun _ _ => Bool.false_le _⟩

theorem not_iso437816 : ¬ IsIso arrow437816.{u} := by
  intro h
  have g := (inv arrow437816.{u}).component PUnit.unit PUnit.unit
  exact absurd g (by decide)

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_437816.main := by
  rintro ⟨C, cat, a, b, ⟨e⟩⟩
  apply OMA.Helpers.not_iso437816
  have : IsIso (e.functor.map OMA.Helpers.arrow437816) := by
    refine ⟨⟨Discrete.eqToHom (Discrete.eq_of_hom (e.functor.map OMA.Helpers.arrow437816)).symm,
      ?_, ?_⟩⟩ <;> rfl
  exact isIso_of_reflects_iso _ e.functor
