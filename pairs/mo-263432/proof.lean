import OMAStatements.S_mo_263432
import Mathlib

/-! Elementary bounds: the disc of radius 1/2 around (1/2, 1/2) lies in the unit square, and two points of the
unit square are at squared distance at most 1 + 1. -/

theorem OMA.solution : type_of% @OMA.S_mo_263432.main := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x y h
    have hx : (x - 1/2) ^ 2 ≤ 1/4 := by nlinarith [sq_nonneg (y - 1/2)]
    have hy : (y - 1/2) ^ 2 ≤ 1/4 := by nlinarith [sq_nonneg (x - 1/2)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x - 1/2), sq_nonneg (y - 1/2)]
  · intro x₁ y₁ x₂ y₂ h1 h2 h3 h4 h5 h6 h7 h8
    have ha : (x₁ - x₂) ^ 2 ≤ 1 := by nlinarith
    have hb : (y₁ - y₂) ^ 2 ≤ 1 := by nlinarith
    linarith
