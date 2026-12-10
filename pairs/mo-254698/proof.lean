import OMAStatements.S_mo_254698
import Mathlib

/-! Direct substitution: both generators preserve `xy - z^2 + 1`, and `g1` swaps back. -/

open OMA.S_mo_254698 in
theorem OMA.solution : type_of% @OMA.S_mo_254698.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, z⟩ hp
    simp only [V, Set.mem_setOf_eq, g1, g2] at hp ⊢
    constructor
    · linear_combination hp
    · linear_combination hp
  · rintro ⟨x, y, z⟩
    simp [g1]
