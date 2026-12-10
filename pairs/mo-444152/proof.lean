import OMAStatements.S_mo_444152
import Mathlib

namespace OMA.Helpers

open CategoryTheory CategoryTheory.Limits

universe v u v' u'

/-- A cone whose apex is initial is an initial cone. -/
noncomputable def m444ConeInit {J : Type u} [Category.{v} J] {C : Type u'} [Category.{v'} C]
    {F : J ⥤ C} (c : Cone F) (h : IsInitial c.pt) : IsInitial c :=
  IsInitial.ofUniqueHom (fun d => { hom := h.to d.pt, w := fun _ => h.hom_ext _ _ })
    (fun _ m => ConeMorphism.ext _ _ (h.hom_ext _ _))

/-- A cocone whose apex is terminal is a terminal cocone. -/
noncomputable def m444CoconeTerm {J : Type u} [Category.{v} J] {C : Type u'} [Category.{v'} C]
    {F : J ⥤ C} (c : Cocone F) (h : IsTerminal c.pt) : IsTerminal c :=
  IsTerminal.ofUniqueHom (fun d => { hom := h.from d.pt, w := fun _ => h.hom_ext _ _ })
    (fun _ m => CoconeMorphism.ext _ _ (h.hom_ext _ _))

end OMA.Helpers

open CategoryTheory CategoryTheory.Limits OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_444152.main := by
  intro J _ C _ F
  constructor
  · intro Z hZ
    let cZ : Cone F :=
      { pt := Z
        π := { app := fun j => hZ.to (F.obj j), naturality := fun _ _ _ => hZ.hom_ext _ _ } }
    have hcZ : IsInitial cZ := m444ConeInit cZ hZ
    refine ⟨⟨cZ, rfl, ⟨hcZ⟩⟩, fun c => ⟨fun ⟨hc⟩ => ?_, fun ⟨hp⟩ => ⟨m444ConeInit c hp⟩⟩⟩
    exact ⟨hZ.ofIso ((Cones.forget F).mapIso (hcZ.uniqueUpToIso hc))⟩
  · intro Z hZ
    let cZ : Cocone F :=
      { pt := Z
        ι := { app := fun j => hZ.from (F.obj j), naturality := fun _ _ _ => hZ.hom_ext _ _ } }
    have hcZ : IsTerminal cZ := m444CoconeTerm cZ hZ
    refine ⟨⟨cZ, rfl, ⟨hcZ⟩⟩, fun c => ⟨fun ⟨hc⟩ => ?_, fun ⟨hp⟩ => ⟨m444CoconeTerm c hp⟩⟩⟩
    exact ⟨hZ.ofIso ((Cocones.forget F).mapIso (hcZ.uniqueUpToIso hc))⟩
