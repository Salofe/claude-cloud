import OMAStatements.S_mo_291012
import Mathlib

/-! The relation is decidable (finitely many row and column permutations), so the quotient is a finite type whose
cardinality the kernel computes. The second claim is arithmetic. -/

namespace OMA.Helpers

open OMA.S_mo_291012

instance grid291012Dec : DecidableRel (gridSetoid 2 3 2).r := fun f g =>
  inferInstanceAs (Decidable (∃ (σ : Equiv.Perm (Fin 2)) (τ : Equiv.Perm (Fin 3)), ∀ i j, g (σ i) (τ j) = f i j))

def gridFin291012 : Fintype (Quotient (gridSetoid 2 3 2)) :=
  @Quotient.fintype _ _ (gridSetoid 2 3 2) grid291012Dec

theorem card291012 : @Fintype.card (Quotient (gridSetoid 2 3 2)) gridFin291012 = 13 := by
  decide +kernel

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_291012.main := by
  refine ⟨?_, by norm_num⟩
  rw [@Nat.card_eq_fintype_card _ OMA.Helpers.gridFin291012]
  exact OMA.Helpers.card291012
