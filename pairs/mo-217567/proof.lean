import OMAStatements.S_mo_217567
import Mathlib

/-! The defining expression of `g` is symmetric under `x ↦ 1 - x`, and clearing the denominators
`x (1 - x)` turns the second claim into a polynomial identity. -/

open OMA.S_mo_217567 in
theorem OMA.solution : type_of% @OMA.S_mo_217567.main := by
  intro x h0 h1
  have hx : x ≠ 0 := ne_of_gt h0
  have hx1 : 1 - x ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · simp only [g]
    have e : 1 - (1 - x) = x := by ring
    rw [e]
    congr 1
    · ring
    · ring
  · simp only [g]
    field_simp
    ring
