import OMAStatements.S_mo_188699
import Mathlib

/-! The image of a commutative group is commutative, but two transpositions of `Fin 3` do not commute. -/

theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hf
  obtain ⟨x, hx⟩ := hf (Equiv.swap 0 1)
  obtain ⟨y, hy⟩ := hf (Equiv.swap 1 2)
  have hc : f x * f y = f y * f x := by rw [← map_mul, ← map_mul, mul_comm]
  rw [hx, hy] at hc
  exact absurd hc (by decide)
