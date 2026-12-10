import OMAStatements.S_mo_254203
import Mathlib

/-! Disproof of the printed formula. Take `ρ` the normalized smooth bump on the unit ball and
`u = 1`. For `x ∈ [1,2]` and `ε < 1` the factor `ρ (x/ε)` vanishes, so the printed mollification
is `0` and the left side is `‖1‖ = 1`, while `deriv u = 0` makes the right side `0`. -/

namespace OMA.Helpers

open MeasureTheory OMA.S_mo_254203

noncomputable def bump254203 : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

noncomputable def rho254203 : ℝ → ℝ := bump254203.normed volume

theorem rho254203_support : Function.support rho254203 = Metric.ball (0:ℝ) 1 :=
  bump254203.support_normed_eq

theorem rho254203_zero (z : ℝ) (hz : 1 ≤ z) : rho254203 z = 0 := by
  apply Function.notMem_support.mp
  rw [rho254203_support, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
  rw [abs_of_pos (by linarith)]; exact hz

theorem moll254203_zero (eps x : ℝ) (he : 0 < eps) (he1 : eps < 1) (hx : 1 ≤ x) :
    printedMollification (fun _ => 1) rho254203 eps x = 0 := by
  have : rho254203 (x / eps) = 0 := by
    apply rho254203_zero
    rw [le_div_iff₀ he]; nlinarith
  simp [printedMollification, this]

end OMA.Helpers

open MeasureTheory OMA.Helpers OMA.S_mo_254203 in
theorem OMA.solution : type_of% @OMA.S_mo_254203.main := by
  refine ⟨rho254203, fun _ => 1, bump254203.contDiff_normed, bump254203.hasCompactSupport_normed,
    rho254203_support, bump254203.nonneg_normed, bump254203.integral_normed, contDiff_const,
    memLp_top_const _, ?_, isCompact_Icc, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
  · simp only [deriv_const']; exact memLp_top_const _
  · rintro ⟨C, hC, delta, hdelta, hest⟩
    set eps := min (delta / 2) (1 / 2) with heps
    have he : 0 < eps := lt_min (by linarith) (by norm_num)
    have he1 : eps < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hed : eps < delta := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h := hest eps he hed
    have hl : eLpNorm (fun x : ℝ => (fun _ => (1:ℝ)) x - printedMollification (fun _ => 1)
        rho254203 eps x) ⊤ (volume.restrict (Set.Icc (1 : ℝ) 2)) = 1 := by
      have hae : (fun x : ℝ => (fun _ => (1:ℝ)) x - printedMollification (fun _ => 1)
          rho254203 eps x) =ᵐ[volume.restrict (Set.Icc (1 : ℝ) 2)] fun _ => (1:ℝ) :=
        (ae_restrict_mem measurableSet_Icc).mono fun x hx => by
          simp only [moll254203_zero eps x he he1 hx.1, sub_zero]
      have hne : volume.restrict (Set.Icc (1 : ℝ) 2) ≠ 0 := by
        rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]; norm_num
      rw [eLpNorm_congr_ae hae, eLpNorm_exponent_top, eLpNormEssSup_const _ hne]
      simp
    rw [hl] at h
    simp only [deriv_const'] at h
    have : eLpNorm (fun _ : ℝ => (0:ℝ)) ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 3)) = 0 :=
      eLpNorm_zero' (p := ⊤) (μ := volume.restrict (Set.Ioo (0 : ℝ) 3))
    rw [this, mul_zero] at h
    exact absurd h (by simp)
