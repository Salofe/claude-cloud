import OMAStatements.S_mo_209414
import Mathlib

/-! For a test function `f` the boundary derivatives vanish, so both sides of the identity are
zero: the integrand is the derivative of `f' g`, whose boundary values vanish. Hence every pair
`b` works. For the second part, `u = x^n` has `u 1 = 1` while `‖u‖₂ = (2n+1)^(-1/2)`, so no
constant can bound `|u 1|` by any functional dominated by the `L²` norm. -/

open OMA.S_mo_209414

namespace OMA.Helpers

theorem green209414 (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (b : ℝ × ℝ) : GreenIdentity g b := by
  intro f ⟨hf, _, _, h0, h1⟩
  rw [h0, h1]
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at hf
  obtain ⟨hfd, _, hf1⟩ := contDiff_succ_iff_deriv.mp hf
  obtain ⟨hfdd, hfc⟩ := contDiff_one_iff_deriv.mp hf1
  obtain ⟨hgd, hgc⟩ := contDiff_one_iff_deriv.mp hg
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y => deriv f y * g y)
      (deriv (deriv f) x * g x + deriv f x * deriv g x) x := by
    intro x _
    exact (hfdd x).hasDerivAt.mul (hgd x).hasDerivAt
  have hint : IntervalIntegrable (fun x => deriv (deriv f) x * g x + deriv f x * deriv g x)
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact (hfc.mul hgd.continuous).add (hfdd.continuous.mul hgc)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h0, h1] at this
  have e : (fun x => deriv f x * deriv g x + deriv (deriv f) x * g x) =
      fun x => deriv (deriv f) x * g x + deriv f x * deriv g x := by
    funext x; ring
  rw [e, this]
  ring

theorem pow_sq_int209414 (n : ℕ) : ∫ x in (0 : ℝ)..1, ((fun x : ℝ => x ^ n) x) ^ 2 = 1 / (2 * n + 1) := by
  simp only
  rw [show (∫ x in (0 : ℝ)..1, (x ^ n) ^ 2) = ∫ x in (0 : ℝ)..1, x ^ (2 * n) by
    congr 1; funext x; rw [← pow_mul, mul_comm], integral_pow]
  push_cast
  ring_nf

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_209414.main := by
  refine ⟨fun g hg => ⟨fun b => OMA.Helpers.green209414 g hg b,
    ⟨(0, 0), (1, 0), by simp, OMA.Helpers.green209414 g hg _,
      OMA.Helpers.green209414 g hg _⟩⟩, ?_⟩
  rintro N hN ⟨C, hC, hb⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
  have hu : ContDiff ℝ ⊤ (fun x : ℝ => x ^ n) := contDiff_id.pow n
  have h1 := hb _ hu
  have h2 := hN _ hu
  simp only [one_pow, abs_one] at h1
  rw [OMA.Helpers.pow_sq_int209414 n] at h2
  have hpos : (0 : ℝ) < 2 * n + 1 := by positivity
  have h3 : 1 ≤ C * Real.sqrt (1 / (2 * n + 1)) :=
    le_trans h1 (mul_le_mul_of_nonneg_left h2 hC)
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / (2 * n + 1) by positivity)
  have hs0 := Real.sqrt_nonneg (1 / (2 * n + 1))
  have h4 : 1 ≤ C ^ 2 * (1 / (2 * n + 1)) := by nlinarith
  rw [mul_one_div, le_div_iff₀ hpos] at h4
  have : (n : ℝ) ≥ 0 := Nat.cast_nonneg n
  nlinarith
