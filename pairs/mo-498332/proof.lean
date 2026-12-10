import OMAStatements.S_mo_498332
import Mathlib

/-!
Proof idea. R fully faithful makes the counit an isomorphism, so L (R Y) is isomorphic to Y and
equal to it because D is skeletal; R reflects isomorphisms, giving injectivity on objects. If L is
fully faithful the unit is an isomorphism, and C skeletal gives R (L X) = X.
-/

namespace OMA.Helpers
open CategoryTheory

theorem mo498332_main : type_of% @OMA.S_mo_498332.main := by
  intro C D _ _ hC hD L R hadj hRfull hRfaith
  obtain ⟨adj⟩ := hadj
  have h1 : ∀ Y : D, L.obj (R.obj Y) = Y := fun Y => hD ⟨asIso (adj.counit.app Y)⟩
  refine ⟨⟨h1, fun a b hab => hD ⟨R.preimageIso (eqToIso hab)⟩, fun X => h1 (L.obj X),
    fun Y => congrArg R.obj (h1 Y)⟩, fun hLfull hLfaith X => ?_⟩
  exact (hC ⟨asIso (adj.unit.app X)⟩).symm

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_498332.main := OMA.Helpers.mo498332_main
