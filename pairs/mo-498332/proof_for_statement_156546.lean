import OMAStatements.S_mo_498332
import Mathlib

/-!
Proof for the statement of PR 156546. The first part is Mathlib's characterisation of left adjoints
by terminal costructured arrows. Two right adjoints of L are isomorphic (rightAdjointUniq), so their
values are isomorphic objects of the skeletal category C, hence equal.
-/

namespace OMA.Helpers
open CategoryTheory Limits

theorem mo498332_alt : type_of% @OMA.S_mo_498332.main := by
  intro C D _ _ hC _ L
  exact ⟨isLeftAdjoint_iff_hasTerminal_costructuredArrow,
    fun R S h1 h2 Y => hC ⟨(h1.rightAdjointUniq h2).app Y⟩⟩

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_498332.main := OMA.Helpers.mo498332_alt
