import OMAStatements.S_arxiv_2402_08262
import Mathlib

/-!
Proof idea: termwise differentiation. Write `₂F₁ a b c z = ∑ T n z^n`. On the ball of radius
`r = (‖z‖ + 1) / 2 < 1` the derivative terms `T n n y^(n-1)` are bounded by `u n = ‖T n‖ n r^(n-1)`.
The coefficient identity `(n + 1) T (n+1) = (a b / c) T' n`, with `T'` the coefficients for
`(a+1, b+1, c+1)`, shows `u (n+1) = ‖a b / c‖ ‖T' n‖ r^n`, which is summable because the series
for `(a+1, b+1, c+1)` has radius at least `1` (it is `1`, or infinite when `a + 1` or `b + 1` is a
nonpositive integer; `c + 1` never is). Then `hasDerivAt_tsum_of_isPreconnected` and the same
identity, after shifting the index, give the formula.
-/

open Polynomial

namespace OMA.Helpers

theorem hyp2f1_poch_ne (c : ℂ) (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (n : ℕ) :
    (ascPochhammer ℂ n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, -, hk⟩
  exact hc k (by rw [hk]; ring)

theorem hyp2f1_poch_succ_ne (c : ℂ) (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (n : ℕ) :
    (ascPochhammer ℂ n).eval (c + 1) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, -, hk⟩
  exact hc (k + 1) (by push_cast; linear_combination hk)

theorem hyp2f1_coeff_shift (a b c : ℂ) (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (n : ℕ) :
    ((n : ℂ) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      a * b / c * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n := by
  have h0 : c ≠ 0 := by simpa using hc 0
  have hp := hyp2f1_poch_succ_ne c hc n
  have hf : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_left, eval_mul, eval_X,
    eval_comp, eval_add, eval_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem hyp2f1_radius_ge (a b c : ℂ) (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) :
    (1 : ENNReal) ≤ (ordinaryHypergeometricSeries ℂ (a + 1) (b + 1) (c + 1)).radius := by
  by_cases h : ∀ kn : ℕ, (kn : ℂ) ≠ -(a + 1) ∧ (kn : ℂ) ≠ -(b + 1) ∧ (kn : ℂ) ≠ -(c + 1)
  · rw [ordinaryHypergeometricSeries_radius_eq_one ℂ _ _ _ h]
  · push Not at h
    obtain ⟨kn, hkn⟩ := h
    by_cases ha : (kn : ℂ) = -(a + 1)
    · have : a + 1 = -(kn : ℂ) := by rw [ha]; ring
      rw [this, ordinaryHypergeometric_radius_top_of_neg_nat₁]
      exact le_top
    · by_cases hb : (kn : ℂ) = -(b + 1)
      · have : b + 1 = -(kn : ℂ) := by rw [hb]; ring
        rw [this, ordinaryHypergeometric_radius_top_of_neg_nat₂]
        exact le_top
      · exfalso
        have hcc := hkn ha hb
        exact hc (kn + 1) (by push_cast; linear_combination hcc)

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_08262.main := by
  intro a b c z hc hz
  set T : ℕ → ℂ := fun n => ordinaryHypergeometricCoefficient a b c n with hT
  set T' : ℕ → ℂ := fun n => ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n with hT'
  have hshift : ∀ n : ℕ, ((n : ℂ) + 1) * T (n + 1) = a * b / c * T' n :=
    fun n => OMA.Helpers.hyp2f1_coeff_shift a b c hc n
  set r : NNReal := ⟨(‖z‖ + 1) / 2, by positivity⟩ with hr
  have hr1 : (r : ℝ) < 1 := by change (‖z‖ + 1) / 2 < 1; linarith
  have hzr : ‖z‖ < (r : ℝ) := by change ‖z‖ < (‖z‖ + 1) / 2; linarith
  have hrad : (r : ENNReal) < (ordinaryHypergeometricSeries ℂ (a + 1) (b + 1) (c + 1)).radius := by
    refine lt_of_lt_of_le ?_ (OMA.Helpers.hyp2f1_radius_ge a b c hc)
    exact_mod_cast hr1
  have hsum' : Summable fun n => ‖T' n‖ * (r : ℝ) ^ n := by
    have := (ordinaryHypergeometricSeries ℂ (a + 1) (b + 1) (c + 1)).summable_norm_mul_pow hrad
    simpa [ordinaryHypergeometricSeries, FormalMultilinearSeries.ofScalars_norm, hT'] using this
  set u : ℕ → ℝ := fun n => ‖T n‖ * n * (r : ℝ) ^ (n - 1) with hu
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 1]
    have e : (fun n => u (n + 1)) = fun n => ‖a * b / c‖ * (‖T' n‖ * (r : ℝ) ^ n) := by
      funext n
      simp only [hu, Nat.add_sub_cancel]
      have h1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
        rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        push_cast; ring
      have hn : ‖((n : ℂ) + 1) * T (n + 1)‖ = ‖a * b / c * T' n‖ := by rw [hshift n]
      rw [norm_mul ((n : ℂ) + 1) (T (n + 1)), norm_mul (a * b / c) (T' n), h1] at hn
      push_cast
      rw [show ‖T (n + 1)‖ * ((n : ℝ) + 1) * (r : ℝ) ^ n =
        (((n : ℝ) + 1) * ‖T (n + 1)‖) * (r : ℝ) ^ n by ring, hn]
      ring
    rw [e]
    exact hsum'.mul_left _
  set g : ℕ → ℂ → ℂ := fun n y => T n * y ^ n with hg
  set g' : ℕ → ℂ → ℂ := fun n y => T n * ((n : ℂ) * y ^ (n - 1)) with hg'
  have hball_open : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
  have hball_conn : IsPreconnected (Metric.ball (0 : ℂ) r) := (convex_ball _ _).isPreconnected
  have hderiv : ∀ n y, y ∈ Metric.ball (0 : ℂ) r → HasDerivAt (g n) (g' n y) y :=
    fun n y _ => (hasDerivAt_pow n y).const_mul (T n)
  have hbound : ∀ n y, y ∈ Metric.ball (0 : ℂ) r → ‖g' n y‖ ≤ u n := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    simp only [hg', hu, norm_mul, norm_pow, Complex.norm_natCast]
    have : ‖y‖ ^ (n - 1) ≤ (r : ℝ) ^ (n - 1) := pow_le_pow_left₀ (norm_nonneg _) hy.le _
    have h2 : 0 ≤ ‖T n‖ * (n : ℝ) := by positivity
    calc ‖T n‖ * ((n : ℝ) * ‖y‖ ^ (n - 1)) = (‖T n‖ * n) * ‖y‖ ^ (n - 1) := by ring
      _ ≤ (‖T n‖ * n) * (r : ℝ) ^ (n - 1) := mul_le_mul_of_nonneg_left this h2
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self (by
    have : (0 : ℝ) < r := lt_of_le_of_lt (norm_nonneg z) hzr
    exact_mod_cast this)
  have hg0 : Summable fun n => g n 0 := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have : n ≠ 0 := by simpa using hn
    simp [hg, zero_pow this]
  have hzmem : z ∈ Metric.ball (0 : ℂ) r := by rwa [Metric.mem_ball, dist_zero_right]
  have hD := hasDerivAt_tsum_of_isPreconnected hu_sum hball_open hball_conn hderiv hbound h0mem
    hg0 hzmem
  have hF : (ordinaryHypergeometric a b c : ℂ → ℂ) = fun y => ∑' n, g n y := by
    funext y
    simp only [hg, hT]
    rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
    simp [smul_eq_mul]
  rw [hF, hD.deriv]
  have hsg' : Summable (fun n => g' n z) :=
    Summable.of_norm_bounded hu_sum (fun n => hbound n z hzmem)
  rw [hsg'.tsum_eq_zero_add]
  have e0 : g' 0 z = 0 := by simp [hg']
  have e1 : ∀ n : ℕ, g' (n + 1) z = a * b / c * (T' n * z ^ n) := by
    intro n
    simp only [hg', Nat.add_sub_cancel]
    push_cast
    rw [show T (n + 1) * (((n : ℂ) + 1) * z ^ n) = ((n : ℂ) + 1) * T (n + 1) * z ^ n by ring,
      hshift n]
    ring
  rw [e0, zero_add]
  simp_rw [e1]
  rw [tsum_mul_left]
  congr 1
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  simp [smul_eq_mul, hT']
