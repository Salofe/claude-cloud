import OMAStatements.S_oeis_a213687
import Mathlib

namespace OMA.Helpers

/-- The Erdős–Straus identity for `p = 3 + 4k + 7t + 8kt`, over the rationals. -/
theorem a213687_identity (k t : ℚ) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    4 / (3 + 4 * k + 7 * t + 8 * k * t) =
      1 / (2 * (3 + 4 * k + 7 * t + 8 * k * t) * (1 + k)) + 1 / ((1 + k) * (2 * t + 1)) +
        1 / (2 * (1 + k) * (2 * t + 1) * (3 + 4 * k + 7 * t + 8 * k * t)) := by
  have hp : (0 : ℚ) < 3 + 4 * k + 7 * t + 8 * k * t := by positivity
  have h1 : (0 : ℚ) < 1 + k := by positivity
  have h2 : (0 : ℚ) < 2 * t + 1 := by positivity
  field_simp
  ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a213687.main := by
  intro k t
  refine ⟨by omega, by positivity, by positivity, by positivity, ?_⟩
  have h := OMA.Helpers.a213687_identity (k : ℚ) (t : ℚ) (Nat.cast_nonneg k) (Nat.cast_nonneg t)
  push_cast
  exact h
