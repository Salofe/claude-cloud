import OMAStatements.S_mo_316932
import Mathlib

/-! Absolute part: the straight-line homotopy `(1 - s) f` joins any continuous `f` to the entire
function `0`. Relative part: `f z = Re z` maps the strip onto the real axis, but an entire `g`
mapping the strip onto the real axis is impossible: by the open mapping theorem `g` is constant (its
image is a point, not the whole axis) or open (the image of a small disc would be an open subset of
the real axis, which has empty interior). -/

open OMA.S_mo_316932

namespace OMA.Helpers

theorem no_entire316932 (g : ℂ → ℂ) (hg : Differentiable ℂ g) (himg : g '' strip = realAxis) :
    False := by
  have hA : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  have hmem : ∀ z, |z.im| < 1 → ∃ r : ℝ, (r : ℂ) = g z := by
    intro z hz
    have : g z ∈ realAxis := himg ▸ Set.mem_image_of_mem g (show z ∈ strip from hz)
    exact this
  rcases hA.is_constant_or_isOpenMap with ⟨w, hw⟩ | hopen
  · have h0 : (0 : ℂ) ∈ g '' strip := himg ▸ ⟨0, rfl⟩
    have h1 : (1 : ℂ) ∈ g '' strip := himg ▸ ⟨1, by simp⟩
    obtain ⟨z0, _, hz0⟩ := h0
    obtain ⟨z1, _, hz1⟩ := h1
    rw [hw] at hz0 hz1
    exact one_ne_zero (hz1.symm.trans hz0)
  · have ho := hopen _ (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1 / 2))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho (g 0) ⟨0, by simp, rfl⟩
    have hin : g 0 + Complex.I * ((δ / 2 : ℝ) : ℂ) ∈ g '' Metric.ball 0 (1 / 2) := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    obtain ⟨z, hz, hgz⟩ := hin
    have hzs : |z.im| < 1 := by
      have h1 : ‖z‖ < 1 / 2 := by simpa using hz
      have h2 := Complex.abs_im_le_norm z
      linarith
    obtain ⟨r, hr⟩ := hmem z hzs
    obtain ⟨r0, hr0⟩ := hmem 0 (by simp)
    have := congrArg Complex.im (hr.trans hgz)
    rw [← hr0] at this
    simp at this
    linarith

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_316932.main := by
  refine ⟨fun f hf => ⟨fun _ => 0, differentiable_const 0,
    fun p => ((1 - (p.2 : ℝ) : ℝ) : ℂ) * f p.1, ⟨by fun_prop, fun x => by simp,
      fun x => by simp⟩⟩, ?_⟩
  refine ⟨fun z => ((z.re : ℝ) : ℂ), by fun_prop, ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨z, _, rfl⟩; exact ⟨z.re, rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨(r : ℂ), by simp [strip], by simp⟩
  · rintro ⟨g, hg, H, ⟨_, _, h1⟩, hs⟩
    have := hs ⟨1, by simp⟩
    simp only [h1] at this
    exact OMA.Helpers.no_entire316932 g hg this
