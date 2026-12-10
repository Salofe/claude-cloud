import OMAStatements.S_mo_250671
import Mathlib

/-! In `ZMod 4` the term `4 a c` vanishes and every square is `0` or `1`: check the four residues of `b`. -/

theorem OMA.solution : type_of% @OMA.S_mo_250671.main := by
  intro a b c
  push_cast
  have h4 : (4 : ZMod 4) = 0 := rfl
  rw [h4, zero_mul, zero_mul, sub_zero]
  generalize (b : ZMod 4) = x
  revert x
  decide
