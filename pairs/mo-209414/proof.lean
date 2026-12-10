import OMAStatements.S_mo_209414
import Mathlib

open OMA.S_mo_209414 in
theorem OMA.solution : type_of% @OMA.S_mo_209414.main := by
  have green : ∀ g : ℝ → ℝ, ContDiff ℝ 1 g → ∀ b : ℝ × ℝ, GreenIdentity g b := by
    intro g hg b f ⟨hf, _, _, hd0, hd1⟩
    rw [hd0, hd1]
    have hf2 : ContDiff ℝ (1 + 1) f := hf
    obtain ⟨hfd, -, hf1⟩ := contDiff_succ_iff_deriv.mp hf2
    have hf1' : ContDiff ℝ (0 + 1) (deriv f) := hf1
    obtain ⟨hfdd, -, hf0⟩ := contDiff_succ_iff_deriv.mp hf1'
    have hg' : ContDiff ℝ (0 + 1) g := hg
    obtain ⟨hgd, -, hg0⟩ := contDiff_succ_iff_deriv.mp hg'
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x => deriv f x * g x)
        (deriv f x * deriv g x + deriv (deriv f) x * g x) x := by
      intro x _
      exact (((hfdd x).hasDerivAt).mul ((hgd x).hasDerivAt)).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun x => deriv f x * deriv g x + deriv (deriv f) x * g x)
        MeasureTheory.volume 0 1 := by
      apply Continuous.intervalIntegrable
      exact (hf1.continuous.mul hg0.continuous).add (hf0.continuous.mul hgd.continuous)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hd0, hd1]
    ring
  refine ⟨fun g hg => ⟨green g hg, (0, 0), (1, 0), by simp, green g hg _, green g hg _⟩, ?_⟩
  rintro N hN ⟨C, hC0, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
  have hu : ContDiff ℝ ⊤ (fun x : ℝ => x ^ n) := contDiff_id.pow n
  have h1 := hC _ hu
  have h2 := hN _ hu
  have hI : (∫ x in (0 : ℝ)..1, ((fun x : ℝ => x ^ n) x) ^ 2) = 1 / (2 * n + 1) := by
    simp only [← pow_mul]
    rw [integral_pow]
    push_cast
    ring
  rw [hI] at h2
  simp only [one_pow, abs_one] at h1
  have hs : Real.sqrt (1 / (2 * (n : ℝ) + 1)) ^ 2 = 1 / (2 * n + 1) :=
    Real.sq_sqrt (by positivity)
  have hsn : 0 ≤ Real.sqrt (1 / (2 * (n : ℝ) + 1)) := Real.sqrt_nonneg _
  have h3 : 1 ≤ C * Real.sqrt (1 / (2 * (n : ℝ) + 1)) := h1.trans (mul_le_mul_of_nonneg_left h2 hC0)
  have h4 : 1 ≤ C ^ 2 * (1 / (2 * (n : ℝ) + 1)) := by
    rw [← hs]
    nlinarith [h3]
  have hpos : (0 : ℝ) < 2 * n + 1 := by positivity
  rw [mul_one_div, le_div_iff₀ hpos] at h4
  have : (n : ℝ) ≥ 0 := Nat.cast_nonneg n
  linarith
