import OMAStatements.S_mo_255229
import Mathlib

/-!
Disproof of the guess in MathOverflow 255229, for both conventions in the statement.
Take t = 99/100, p = 1/2, phi = 1. Every Beta value B(1+s, 2-s) with s in [0,1] is at least
the integral of u(1-u), which is 1/6, so the left side is at most 6 * (1 - t) = 6/100.
The incomplete Beta integral B(1/2; t, 2-t) is at least the integral of (1-u) over [0,1/2],
which is 3/8, and B(t, 2-t) lies between 1/2 and 1/t = 100/99. Hence neither the plain nor the
regularized right side equals the left side.
-/

namespace OMA.Helpers

open OMA.S_mo_255229 intervalIntegral

/-- Polynomial lower kernel: the integral of `u (1 - u)` over the unit interval. -/
lemma mo255229_poly_int : ∫ u in (0:ℝ)..1, u * (1 - u) = 1 / 6 := by
  have e : (fun u : ℝ => u * (1 - u)) = fun u => u - u ^ 2 := by funext u; ring
  rw [e, integral_sub, integral_id, integral_pow]
  · norm_num
  · exact intervalIntegral.intervalIntegrable_id
  · exact (continuous_pow 2).intervalIntegrable 0 1

lemma mo255229_lin_int (x : ℝ) : ∫ u in (0:ℝ)..x, (1 - u) = x - x ^ 2 / 2 := by
  rw [integral_sub, integral_id]
  · simp
  · exact intervalIntegrable_const
  · exact intervalIntegral.intervalIntegrable_id

/-- The Beta values in the denominator of the left side are at least `1/6` when `φ = 1`. -/
lemma mo255229_beta_lower (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1:ℝ) / 6 ≤ betaFn (1 + s * 1) (1 + 1 * (1 - s)) := by
  unfold betaFn
  have e1 : (1 + s * 1) - 1 = s := by ring
  have e2 : (1 + 1 * (1 - s)) - 1 = 1 - s := by ring
  rw [e1, e2, ← mo255229_poly_int]
  apply integral_mono_on (by norm_num)
  · exact (by fun_prop : Continuous fun u : ℝ => u * (1 - u)).intervalIntegrable 0 1
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul
    · exact continuousOn_id.rpow_const (fun _ _ => Or.inr hs0)
    · exact (continuousOn_const.sub continuousOn_id).rpow_const (fun _ _ => Or.inr (by linarith))
  · intro u hu
    obtain ⟨hu0, hu1⟩ := hu
    have h1 : u ≤ u ^ s := by
      calc u = u ^ (1:ℝ) := (Real.rpow_one u).symm
        _ ≤ u ^ s := Real.rpow_le_rpow_of_exponent_ge' hu0 hu1 hs0 hs1
    have h2 : 1 - u ≤ (1 - u) ^ (1 - s) := by
      calc 1 - u = (1 - u) ^ (1:ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 - u) ^ (1 - s) :=
          Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) (by linarith) (by linarith)
    exact mul_le_mul h1 h2 (by linarith) (Real.rpow_nonneg hu0 s)

/-- The left side at `t = 99/100`, `p = 1/2`, `φ = 1` is at most `6/100`. -/
lemma mo255229_lhs_le : lhs (99 / 100) (1 / 2) 1 ≤ 6 * (1 / 100) := by
  unfold lhs
  have h := norm_integral_le_of_norm_le_const (a := 99 / 100) (b := 1) (C := 6)
    (f := fun s : ℝ => (1 / 2 : ℝ) ^ (s * 1) * (1 - 1 / 2) ^ (1 * (1 - s)) /
      betaFn (1 + s * 1) (1 + 1 * (1 - s))) ?_
  · have e : |(1:ℝ) - 99 / 100| = 1 / 100 := by norm_num [abs_of_pos]
    rw [e] at h
    exact le_trans (le_abs_self _) (by simpa only [Real.norm_eq_abs] using h)
  · intro s hs
    rw [Set.uIoc_of_le (by norm_num)] at hs
    obtain ⟨hs0, hs1⟩ := hs
    have hB := mo255229_beta_lower s (by linarith) hs1
    have hBpos : 0 < betaFn (1 + s * 1) (1 + 1 * (1 - s)) := by linarith
    have hn1 : (1 / 2 : ℝ) ^ (s * 1) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    have hn2 : (1 - 1 / 2 : ℝ) ^ (1 * (1 - s)) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    have hn1' : 0 ≤ (1 / 2 : ℝ) ^ (s * 1) := Real.rpow_nonneg (by norm_num) _
    have hn2' : 0 ≤ (1 - 1 / 2 : ℝ) ^ (1 * (1 - s)) := Real.rpow_nonneg (by norm_num) _
    have hnum : (1 / 2 : ℝ) ^ (s * 1) * (1 - 1 / 2) ^ (1 * (1 - s)) ≤ 1 := mul_le_one₀ hn1 hn2' hn2
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hn1' hn2') hBpos.le),
      div_le_iff₀ hBpos]
    linarith

/-- Integrability of `u ^ a * (1 - u) ^ b` near the origin. -/
lemma mo255229_integrable (a b x : ℝ) (ha : -1 < a) (hb0 : 0 ≤ b) :
    IntervalIntegrable (fun u : ℝ => u ^ a * (1 - u) ^ b) MeasureTheory.volume 0 x := by
  apply (intervalIntegrable_rpow' ha).mul_continuousOn
  exact (continuousOn_const.sub continuousOn_id).rpow_const (fun _ _ => Or.inr hb0)

lemma mo255229_inc_ge (a b x : ℝ) (ha : -1 < a) (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x - x ^ 2 / 2 ≤ ∫ u in (0:ℝ)..x, u ^ a * (1 - u) ^ b := by
  rw [← mo255229_lin_int]
  apply integral_mono_on_of_le_Ioo hx0.le
  · exact intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_id
  · exact mo255229_integrable a b x ha hb0
  · intro u hu
    obtain ⟨hu0, hux⟩ := hu
    have h1 : 1 ≤ u ^ a := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 (by linarith) ha0
    have h2 : 1 - u ≤ (1 - u) ^ b := by
      calc 1 - u = (1 - u) ^ (1:ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 - u) ^ b :=
          Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) hb0 hb1
    have h3 : 0 ≤ 1 - u := by linarith
    nlinarith

lemma mo255229_beta_upper (a b : ℝ) (ha : -1 < a) (hb0 : 0 ≤ b) :
    ∫ u in (0:ℝ)..1, u ^ a * (1 - u) ^ b ≤ 1 / (a + 1) := by
  have hI : ∫ u in (0:ℝ)..1, u ^ a = 1 / (a + 1) := by
    rw [integral_rpow (Or.inl ha)]
    rw [Real.zero_rpow (by linarith), Real.one_rpow]
    ring
  rw [← hI]
  apply integral_mono_on_of_le_Ioo (by norm_num)
  · exact mo255229_integrable a b 1 ha hb0
  · exact intervalIntegrable_rpow' ha
  · intro u hu
    obtain ⟨hu0, hu1⟩ := hu
    have h1 : 0 ≤ u ^ a := Real.rpow_nonneg hu0.le a
    have h2 : (1 - u) ^ b ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hb0
    calc u ^ a * (1 - u) ^ b ≤ u ^ a * 1 := mul_le_mul_of_nonneg_left h2 h1
      _ = u ^ a := mul_one _

end OMA.Helpers

open OMA.Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255229.main) := by
  intro h
  have hL := mo255229_lhs_le
  have hI : (1 / 2 : ℝ) - (1 / 2) ^ 2 / 2 ≤
      OMA.S_mo_255229.incBeta (1 / 2) (99 / 100 * 1) (1 + 1 * (1 - 99 / 100)) :=
    mo255229_inc_ge _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hBl : (1 : ℝ) - 1 ^ 2 / 2 ≤
      OMA.S_mo_255229.betaFn (99 / 100 * 1) (1 + 1 * (1 - 99 / 100)) :=
    mo255229_inc_ge _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hBu : OMA.S_mo_255229.betaFn (99 / 100 * 1) (1 + 1 * (1 - 99 / 100)) ≤
      1 / ((99 / 100 * 1 - 1) + 1) :=
    mo255229_beta_upper _ _ (by norm_num) (by norm_num)
  rcases h with h | h
  · have e := h (99 / 100) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    rw [e] at hL
    norm_num at hI hL
    linarith
  · have e := h (99 / 100) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    rw [e] at hL
    have hpos : 0 < OMA.S_mo_255229.betaFn (99 / 100 * 1) (1 + 1 * (1 - 99 / 100)) := by
      norm_num at hBl ⊢
      linarith
    rw [div_le_iff₀ hpos] at hL
    norm_num at hI hBu hL
    nlinarith
