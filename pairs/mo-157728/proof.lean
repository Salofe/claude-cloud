import OMAStatements.S_mo_157728
import Mathlib

namespace OMA.Helpers.Mo157728
open CategoryTheory CategoryTheory.Join

instance subsingleton_to_leftUnit (Z : Join Type Type) :
    Subsingleton (Z ⟶ (left PUnit : Join Type Type)) := by
  cases Z with
  | left z =>
    constructor
    intro f g
    cases f; cases g
    congr 1
    ext x
  | right z =>
    constructor
    intro f _
    exact (false_of_right_to_left f).elim

instance subsingleton_from_rightEmpty (Z : Join Type Type) :
    Subsingleton ((right Empty : Join Type Type) ⟶ Z) := by
  cases Z with
  | left z =>
    constructor
    intro f _
    exact (false_of_right_to_left f).elim
  | right z =>
    constructor
    intro f g
    cases f; cases g
    congr 1
    ext x
    exact x.elim

instance mono_edgeUnit : Mono (edge PUnit PUnit : (left PUnit : Join Type Type) ⟶ right PUnit) :=
  ⟨fun _ _ _ => Subsingleton.elim _ _⟩

theorem no_classifier (c : Subobject.Classifier (Join Type Type)) : False := by
  have hP := c.isPullback (edge PUnit PUnit : (left PUnit : Join Type Type) ⟶ right PUnit)
  let h0 : (right Empty : Join Type Type) ⟶ right PUnit :=
    ULift.up (TypeCat.ofHom (fun _ : Empty => PUnit.unit))
  have l := hP.lift h0 (c.χ₀ _) (subsingleton_from_rightEmpty c.Ω |>.elim _ _)
  exact false_of_right_to_left l

end OMA.Helpers.Mo157728

open OMA.Helpers.Mo157728 in
theorem OMA.solution : type_of% @OMA.S_mo_157728.main := by
  intro h
  exact no_classifier h.exists_classifier.some
