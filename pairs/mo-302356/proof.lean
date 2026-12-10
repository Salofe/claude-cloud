import OMAStatements.S_mo_302356

open MeasureTheory in
open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_302356.main := by
  rintro ⟨P, hP⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f0 : OMA.S_mo_302356.TestFunction := ⟨b, b.contDiff, b.hasCompactSupport⟩
  set g := (P (P f0)).val with hgdef
  have hg : ContDiff ℝ ∞ g := (P (P f0)).2.1
  have hgc : HasCompactSupport g := (P (P f0)).2.2
  have hg1 : ContDiff ℝ ∞ (deriv g) := hg.iterate_deriv 1
  have hg2 : ContDiff ℝ ∞ (deriv (deriv g)) := hg.iterate_deriv 2
  have hdg : Differentiable ℝ g := hg.differentiable (by simp)
  have hddg : Differentiable ℝ (deriv g) := hg1.differentiable (by simp)
  let h : ℝ → ℝ := fun x => (deriv g x - g x) * Real.exp x
  let h' : ℝ → ℝ := fun x => (deriv (deriv g) x - g x) * Real.exp x
  have hderiv : ∀ x, HasDerivAt h (h' x) x := by
    intro x
    have := (((hddg x).hasDerivAt).sub ((hdg x).hasDerivAt)).mul (Real.hasDerivAt_exp x)
    have e : (deriv (deriv g) x - deriv g x) * Real.exp x + (deriv g - g) x * Real.exp x = h' x := by
      simp only [Pi.sub_apply, h']; ring
    rw [e] at this
    exact this
  have hcs : HasCompactSupport h := (hgc.deriv.sub hgc).mul_right
  have hcs' : HasCompactSupport h' := (hgc.deriv.deriv.sub hgc).mul_right
  have hcont : Continuous h := (hg1.continuous.sub hg.continuous).mul Real.continuous_exp
  have hcont' : Continuous h' :=
    ((hg2.continuous).sub hg.continuous).mul Real.continuous_exp
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (hcont'.integrable_of_hasCompactSupport hcs') (hcont.integrable_of_hasCompactSupport hcs)
  have hh' : h' = fun x => -(b x * Real.exp x) := by
    funext x
    have := hP f0 x
    simp only [h']
    rw [← hgdef] at this
    have e : f0.val x = b x := rfl
    rw [e] at this
    have h2 : deriv (deriv g) x - g x = -(b x) := by linarith
    rw [h2]; ring
  rw [hh', integral_neg, neg_eq_zero] at hzero
  have hpos : 0 < ∫ x, b x * Real.exp x := by
    have hb0 : (fun x => b x * Real.exp x) 0 ≠ 0 := by
      simp only
      rw [b.one_of_mem_closedBall (by simp [b])]
      simp
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (b.continuous.mul Real.continuous_exp) (b.hasCompactSupport.mul_right)
      (fun x => mul_nonneg (b.nonneg) (Real.exp_pos x).le) hb0
  linarith
