import OMAStatements.S_mo_410216
import Mathlib

/-! `IsCoprime`: `(-1/2) (X^2 - 2) + (X/4) (2X) = 1`. The product identity is `ring`. The two quadratics have
degree 2, so they are not units of `ℚ[X]`. -/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_410216.main := by
  intro X
  have hdeg1 : (X ^ 2 - 2 * X + 2 : ℚ[X]).natDegree = 2 := by
    show (Polynomial.X ^ 2 - 2 * Polynomial.X + 2 : ℚ[X]).natDegree = 2
    compute_degree!
  have hdeg2 : (X ^ 2 + 2 * X + 2 : ℚ[X]).natDegree = 2 := by
    show (Polynomial.X ^ 2 + 2 * Polynomial.X + 2 : ℚ[X]).natDegree = 2
    compute_degree!
  refine ⟨⟨C (-1/2), C (1/4) * X, ?_⟩, by ring, ?_, ?_⟩
  · show C (-1/2) * (Polynomial.X ^ 2 - 2) + C (1/4) * Polynomial.X * (2 * Polynomial.X) = (1 : ℚ[X])
    have h2 : (2 : ℚ[X]) = C 2 := rfl
    rw [h2]
    have : C (-1/2 : ℚ) * (Polynomial.X ^ 2 - C 2) + C (1/4) * Polynomial.X * (C 2 * Polynomial.X)
        = C ((-1/2) + (1/4) * 2) * Polynomial.X ^ 2 + C ((-1/2) * (-2)) := by
      simp only [map_add, map_mul, map_neg]
      ring
    rw [this]
    norm_num
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
