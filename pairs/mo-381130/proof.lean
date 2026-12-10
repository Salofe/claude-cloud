import OMAStatements.S_mo_381130
import Mathlib

/-! The orbit map of a continuous action is an open quotient map; images of connected and locally
compact spaces under it are connected and locally compact; properness gives a Hausdorff quotient. -/

theorem OMA.solution : type_of% @OMA.S_mo_381130.main := by
  intro G M _ _ _ _ _ _ _ _ _ _
  have hq : IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G M)) :=
    MulAction.isOpenQuotientMap_quotientMk
  exact ⟨inferInstance, hq.locallyCompactSpace, inferInstance, hq⟩
