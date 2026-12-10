import OMAStatements.S_mo_187194
import Mathlib

/-!
Proof of the statement for MathOverflow 187194 (row-finite matrices and endomorphisms of the free
module).

`rowAction M` sends the basis vector `single i 1` to the row `M i`. Linear maps out of `ι →₀ R` are
determined by their values on these basis vectors (`Finsupp.lhom_ext'`), which gives injectivity,
surjectivity (take the rows `f (single i 1)`), additivity, the reversed composition law (row `i`
of the product is `rowAction N (M i)`), and that the identity matrix acts as the identity.
-/

namespace OMA.Helpers

open OMA.S_mo_187194

theorem single187194 {ι R : Type} [Semiring R] (M : RowFinite ι R) (i : ι) :
    rowAction M (Finsupp.single i 1) = M i := by
  simp [rowAction, Finsupp.linearCombination_single]

end OMA.Helpers

open OMA.Helpers OMA.S_mo_187194 in
theorem OMA.solution : type_of% @OMA.S_mo_187194.main := by
  intro ι R _
  refine ⟨⟨fun M N h => ?_, fun f => ⟨fun i => f (Finsupp.single i 1), ?_⟩⟩, fun M N => ?_,
    fun M N => ?_, ?_⟩
  · funext i
    rw [← single187194 M i, ← single187194 N i, h]
  · apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    simp [single187194]
  · apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    simp [single187194]
  · apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    simp [single187194, rowProduct]
  · apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    simp [single187194]
