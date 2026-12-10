import OMAStatements.S_mo_249457
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_249457

theorem m249_hasDerivAt_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - x) ^ (n + 1)) (-((n : ℝ) + 1) * (1 - x) ^ n) x := by
  have h := ((hasDerivAt_id' x).const_sub 1).fun_pow (n + 1)
  simp only [Nat.add_sub_cancel] at h
  refine h.congr_deriv ?_
  push_cast
  ring

/-- The test function `x (1 - x)^(k+1)`. -/
noncomputable def m249u (k : ℕ) (x : ℝ) : ℝ := x * (1 - x) ^ (k + 1)

theorem m249u_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (m249u k) ((1 - x) ^ (k + 1) - ((k : ℝ) + 1) * x * (1 - x) ^ k) x := by
  have h := (hasDerivAt_id' x).mul (m249_hasDerivAt_pow k x)
  refine h.congr_deriv ?_
  ring

/-- Antiderivative of the Sobolev integrand of `m249u k`. -/
noncomputable def m249F (k : ℕ) (x : ℝ) : ℝ :=
  -(((k : ℝ) + 1) ^ 2 / (2 * k + 1) * (1 - x) ^ (2 * k + 1) - ((k : ℝ) + 2) * (1 - x) ^ (2 * k + 2)
    + (((k : ℝ) + 2) ^ 2 + 1) / (2 * k + 3) * (1 - x) ^ (2 * k + 3)
    - 1 / ((k : ℝ) + 2) * (1 - x) ^ (2 * k + 4) + 1 / (2 * (k : ℝ) + 5) * (1 - x) ^ (2 * k + 5))

theorem m249F_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (m249F k)
      (m249u k x ^ 2 + ((1 - x) ^ (k + 1) - ((k : ℝ) + 1) * x * (1 - x) ^ k) ^ 2) x := by
  have h1 := (m249_hasDerivAt_pow (2 * k) x).const_mul (((k : ℝ) + 1) ^ 2 / (2 * k + 1))
  have h2 := (m249_hasDerivAt_pow (2 * k + 1) x).const_mul ((k : ℝ) + 2)
  have h3 := (m249_hasDerivAt_pow (2 * k + 2) x).const_mul ((((k : ℝ) + 2) ^ 2 + 1) / (2 * k + 3))
  have h4 := (m249_hasDerivAt_pow (2 * k + 3) x).const_mul (1 / ((k : ℝ) + 2))
  have h5 := (m249_hasDerivAt_pow (2 * k + 4) x).const_mul (1 / (2 * (k : ℝ) + 5))
  have h := ((((h1.sub h2).add h3).sub h4).add h5).neg
  unfold m249F
  refine h.congr_deriv ?_
  have a1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have a3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  have a4 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have a5 : (2 * (k : ℝ) + 5) ≠ 0 := by positivity
  unfold m249u
  push_cast
  field_simp
  ring

theorem m249_sobolev (k : ℕ) :
    sobolevSq (m249u k) =
      ((k : ℝ) + 1) ^ 2 / (2 * k + 1) - ((k : ℝ) + 2) + (((k : ℝ) + 2) ^ 2 + 1) / (2 * k + 3)
        - 1 / ((k : ℝ) + 2) + 1 / (2 * (k : ℝ) + 5) := by
  unfold sobolevSq
  have hd : ∀ x, deriv (m249u k) x = (1 - x) ^ (k + 1) - ((k : ℝ) + 1) * x * (1 - x) ^ k :=
    fun x => (m249u_deriv k x).deriv
  simp only [hd]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := m249F k)
    (fun x _ => m249F_deriv k x)]
  · unfold m249F
    simp
  · apply Continuous.intervalIntegrable
    unfold m249u
    fun_prop

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_249457.main := by
  rintro ⟨C, hC⟩
  set k := ⌈C⌉₊ with hk
  have hCk : C ≤ k := Nat.le_ceil C
  have hcd : ContDiff ℝ ⊤ (m249u k) := by
    unfold m249u
    exact contDiff_id.mul ((contDiff_const.sub contDiff_id).pow _)
  have h := hC (m249u k) hcd (by simp [m249u]) (by simp [m249u])
  rw [(m249u_deriv k 0).deriv, m249_sobolev k] at h
  simp only [sub_zero, one_pow, mul_zero, zero_mul] at h
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hS : ((k : ℝ) + 1) ^ 2 / (2 * k + 1) - ((k : ℝ) + 2) + (((k : ℝ) + 2) ^ 2 + 1) / (2 * k + 3)
        - 1 / ((k : ℝ) + 2) + 1 / (2 * (k : ℝ) + 5) =
      (2 * (k : ℝ) ^ 3 + 11 * k ^ 2 + 21 * k + 11) /
        (((k : ℝ) + 2) * (2 * k + 1) * (2 * k + 3) * (2 * k + 5)) := by
    field_simp
    ring
  rw [hS] at h
  set S := (2 * (k : ℝ) ^ 3 + 11 * k ^ 2 + 21 * k + 11) /
        (((k : ℝ) + 2) * (2 * k + 1) * (2 * k + 3) * (2 * k + 5)) with hSdef
  have hS0 : 0 ≤ S := by positivity
  have hS1 : S * ((k : ℝ) + 1) < 1 := by
    rw [hSdef, div_mul_eq_mul_div, div_lt_one (by positivity)]
    nlinarith [hk0, sq_nonneg (k : ℝ), mul_nonneg hk0 (sq_nonneg (k : ℝ))]
  have hsq : 0 ≤ (1 - 1 : ℝ) ^ (k + 1) * 1 := by positivity
  rcases le_or_gt C 0 with hc | hc
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hS0, sq_nonneg (deriv (m249u k) 1)]
  · have : C * S < 1 := by nlinarith
    nlinarith [sq_nonneg (deriv (m249u k) 1)]
