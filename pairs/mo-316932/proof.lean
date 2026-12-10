import OMAStatements.S_mo_316932
import Mathlib

open OMA.S_mo_316932 in
theorem OMA.solution : type_of% @OMA.S_mo_316932.main := by
  refine ⟨fun f hf => ⟨fun _ => 0, differentiable_const 0,
    fun p => ((1 - (p.2 : ℝ) : ℝ) : ℂ) * f p.1, ?_, ?_, ?_⟩, ?_⟩
  · fun_prop
  · intro x; simp
  · intro x; simp
  · refine ⟨fun z => ((z.re : ℝ) : ℂ), by fun_prop, ?_, ?_⟩
    · ext w
      simp only [Set.mem_image, realAxis, Set.mem_range, strip, Set.mem_setOf_eq]
      constructor
      · rintro ⟨z, -, rfl⟩; exact ⟨z.re, rfl⟩
      · rintro ⟨r, rfl⟩; exact ⟨(r : ℂ), by simp, by simp⟩
    · rintro ⟨g, hg, H, hH, hs⟩
      have h1 := hs ⟨1, by simp⟩
      have hg1 : g '' strip = realAxis := by
        rw [← h1]
        congr 1
        funext x
        exact (hH.2.2 x).symm
      have han : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
      rcases han.is_constant_or_isOpenMap with ⟨w, hw⟩ | hopen
      · have h0 : (0 : ℂ) ∈ g '' strip := by rw [hg1]; exact ⟨0, by simp⟩
        have h1' : (1 : ℂ) ∈ g '' strip := by rw [hg1]; exact ⟨1, by simp⟩
        obtain ⟨a, -, ha⟩ := h0
        obtain ⟨b, -, hb⟩ := h1'
        rw [hw] at ha hb
        rw [ha] at hb
        exact zero_ne_one hb
      · have hstrip : IsOpen strip :=
          isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
        have hO : IsOpen realAxis := hg1 ▸ hopen _ hstrip
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO 0 ⟨0, by simp⟩
        have hmem : ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) ε := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          linarith
        obtain ⟨r, hr⟩ := hball hmem
        have := congrArg Complex.im hr
        simp at this
        linarith
