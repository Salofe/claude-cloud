import OMAStatements.S_mo_444152

namespace OMA.Helpers
open CategoryTheory Limits

universe u v u' v'

def ic444152Cone {J : Type u} [Category.{v} J] {C : Type u'} [Category.{v'} C] (F : J ⥤ C)
    {Z : C} (hZ : IsInitial Z) : Cone F where
  pt := Z
  π := { app := fun j => hZ.to (F.obj j), naturality := fun _ _ _ => hZ.hom_ext _ _ }

def ic444152Cocone {J : Type u} [Category.{v} J] {C : Type u'} [Category.{v'} C] (F : J ⥤ C)
    {Z : C} (hZ : IsTerminal Z) : Cocone F where
  pt := Z
  ι := { app := fun j => hZ.from (F.obj j), naturality := fun _ _ _ => hZ.hom_ext _ _ }

def ic444152_coneInit {J : Type u} [Category.{v} J] {C : Type u'} [Category.{v'} C] {F : J ⥤ C}
    (c : Cone F) (hc : IsInitial c.pt) : IsInitial c :=
  IsInitial.ofUniqueHom (fun d => { hom := hc.to d.pt, w := fun _ => hc.hom_ext _ _ })
    (fun d m => ConeMorphism.ext m _ (hc.hom_ext _ _))

def ic444152_coconeTerm {J : Type u} [Category.{v} J] {C : Type u'} [Category.{v'} C]
    {F : J ⥤ C} (c : Cocone F) (hc : IsTerminal c.pt) : IsTerminal c :=
  IsTerminal.ofUniqueHom (fun d => { hom := hc.from d.pt, w := fun _ => hc.hom_ext _ _ })
    (fun d m => CoconeMorphism.ext m _ (hc.hom_ext _ _))

end OMA.Helpers

open CategoryTheory Limits OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_444152.main := by
  intro J _ C _ F
  refine ⟨fun Z hZ => ⟨⟨ic444152Cone F hZ, rfl, ⟨ic444152_coneInit _ hZ⟩⟩, fun c => ?_⟩,
    fun Z hZ => ⟨⟨ic444152Cocone F hZ, rfl, ⟨ic444152_coconeTerm _ hZ⟩⟩, fun c => ?_⟩⟩
  · constructor
    · rintro ⟨hc⟩
      have i := hc.uniqueUpToIso (ic444152_coneInit (ic444152Cone F hZ) hZ)
      exact ⟨IsInitial.ofIso hZ ((Cone.forget F).mapIso i).symm⟩
    · rintro ⟨hc⟩
      exact ⟨ic444152_coneInit c hc⟩
  · constructor
    · rintro ⟨hc⟩
      have i := hc.uniqueUpToIso (ic444152_coconeTerm (ic444152Cocone F hZ) hZ)
      exact ⟨IsTerminal.ofIso hZ ((Cocone.forget F).mapIso i).symm⟩
    · rintro ⟨hc⟩
      exact ⟨ic444152_coconeTerm c hc⟩
