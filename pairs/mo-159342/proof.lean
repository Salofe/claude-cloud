import OMAStatements.S_mo_159342
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_159342.main := by
  intro A B C k1 k2 _ _ _ _
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (OMA.S_mo_159342.grid A B C ≃g OMA.S_mo_159342.grid A B C)
    (Set.powersetCard ((Fin A × Fin B) × Fin C) k1)
