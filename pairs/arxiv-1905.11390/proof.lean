import OMAStatements.S_arxiv_1905_11390
import Mathlib

/-!
Proof idea: put `A = q^t` and `B = q^(γ t) = A^γ`, so `q^(γ t + t) = A B`, `A >= 4`,
`A >= q + 2` and `B >= A^3`. With `D = A - q - 1` in `[1, A]`, the left side is at most
`A^2 / 4 + (A^2 + A) B / 4`, while the right side is at least `2 B^2 / 9 >= 2 A^3 B / 9`,
which is larger since `A >= 4`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_11390.main := by
  intro q t γ hq ht hγ
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set A : ℝ := (q : ℝ) ^ t with hAdef
  set B : ℝ := (q : ℝ) ^ (γ * t) with hBdef
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hA2 : (q : ℝ) ^ 2 ≤ A := pow_le_pow_right₀ hq1 ht
  have hA4 : (4 : ℝ) ≤ A := by nlinarith
  have hAq : (q : ℝ) + 2 ≤ A := by nlinarith
  have hBA : B = A ^ γ := by rw [hBdef, hAdef, ← pow_mul, mul_comm]
  have hB3 : A ^ 3 ≤ B := by rw [hBA]; exact pow_le_pow_right₀ (by linarith) hγ
  have hAB : (q : ℝ) ^ (γ * t + t) = B * A := by rw [pow_add]
  rw [hAB]
  intro h
  set D : ℝ := A - q - 1 with hD
  have hD1 : 1 ≤ D := by linarith
  have hDA : D ≤ A := by linarith
  have hB0 : 0 < B := by nlinarith
  have hA3 : 4 * A ^ 2 ≤ A ^ 3 := by nlinarith
  have hkey : (A ^ 2 + A) * B / 4 + A ^ 2 / 4 < 2 * B ^ 2 / 9 := by
    have f1 : A ^ 3 * B ≤ B * B := mul_le_mul_of_nonneg_right hB3 hB0.le
    have f2 : 4 * A ^ 2 * B ≤ A ^ 3 * B := mul_le_mul_of_nonneg_right hA3 hB0.le
    have h4A : 4 * A ≤ A ^ 2 := by nlinarith
    have f3 : 4 * A * B ≤ A ^ 2 * B := mul_le_mul_of_nonneg_right h4A hB0.le
    have h64 : (64 : ℝ) ≤ B := by nlinarith
    have f4 : A ^ 2 * 64 ≤ A ^ 2 * B := mul_le_mul_of_nonneg_left h64 (sq_nonneg A)
    have f5 : 0 < A ^ 2 * B := by positivity
    have e1 : (A ^ 2 + A) * B = A ^ 2 * B + A * B := by ring
    have e2 : B ^ 2 = B * B := by ring
    rw [e1, e2]
    linarith
  have hE : B + A - q - 1 = B + D := by rw [hD]; ring
  rw [hE] at h
  clear_value D B A
  have hD2 : D ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by linarith) hDA 2
  have hBD : 0 ≤ B * D := mul_nonneg hB0.le (by linarith)
  have hR : 2 * B ^ 2 / 9 ≤ 2 * (B + D) ^ 2 / 9 := by
    have e3 : (B + D) ^ 2 = B ^ 2 + 2 * (B * D) + D ^ 2 := by ring
    rw [e3]
    have := sq_nonneg D
    linarith
  have h' : (A + 1) * (B * A) = (A ^ 2 + A) * B := by ring
  rw [h'] at h
  linarith
