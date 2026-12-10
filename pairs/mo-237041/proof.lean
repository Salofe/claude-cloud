import OMAStatements.S_mo_237041
import Mathlib

/-! The matrix `t^(i+j)` is the outer product of the column `t^i` with the row `t^j`, so its rank is at most 1. -/

theorem OMA.solution : type_of% @OMA.S_mo_237041.main := by
  intro n m t
  have h : (fun (i : Fin n) (j : Fin m) => t ^ (i.val + j.val) : Matrix (Fin n) (Fin m) ℚ) =
      Matrix.vecMulVec (fun i : Fin n => t ^ i.val) (fun j : Fin m => t ^ j.val) := by
    ext i j
    simp [Matrix.vecMulVec_apply, pow_add]
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _
