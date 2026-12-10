import OMAStatements.S_mo_503825

theorem OMA.solution : type_of% @OMA.S_mo_503825.main := by
  intro u v hu hv hu2 hv2 x
  have hu1 : ∀ y, HasDerivAt u (deriv u y) y := fun y => (hu y).hasDerivAt
  have hv1 : ∀ y, HasDerivAt v (deriv v y) y := fun y => (hv y).hasDerivAt
  let p : ℝ → ℝ := fun y => deriv u y * v y + u y * deriv v y
  let q : ℝ → ℝ := fun y => 2 * (deriv u y * deriv v y) - 2 * (u y * v y)
  have e1 : deriv (u * v) = p := by
    funext y
    exact ((hu1 y).mul (hv1 y)).deriv
  have hp : ∀ y, HasDerivAt p (q y) y := by
    intro y
    exact (((hu2 y).mul (hv1 y)).add ((hu1 y).mul (hv2 y))).congr_deriv (by simp only [q]; ring)
  have e2 : deriv p = q := by
    funext y
    exact (hp y).deriv
  have hq : HasDerivAt q (-4 * p x) x := by
    have := ((((hu2 x).mul (hv2 x)).const_mul 2).sub (((hu1 x).mul (hv1 x)).const_mul 2))
    exact this.congr_deriv (by simp only [p]; ring)
  rw [e1, e2, hq.deriv]
  ring
