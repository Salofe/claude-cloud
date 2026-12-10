import OMAStatements.S_mo_392511

/-!
Disproof for MathOverflow 392511 (as formalized): a cohomologically Kähler class need not stay
Kähler in a holomorphic family.

Take the real-linear frames P_t (z₁, z₂) = (z₁ + t z̄₂, z₂), with inverse (w₁ - t w̄₂, w₂). They depend
holomorphically on t, and P_0 is the identity. Take the standard form ω(a, b) = Im(ā₁ b₁ + ā₂ b₂).
It is alternating, and ω(x, i x) = |x|² > 0 and ω(i x, i y) = ω(x, y), so ω is Kähler for P_0. For
t = i s with s > 0 real, the vectors x = (0, 1) and y = (1, 0) give ω(P_t⁻¹(i x), P_t⁻¹(i y)) = -s
but ω(P_t⁻¹ x, P_t⁻¹ y) = s. So ω is not Kähler for P_t, however small t is.
-/

namespace OMA.Helpers

open OMA.S_mo_392511

/-- The frames `P_t (z₁, z₂) = (z₁ + t z̄₂, z₂)`. -/
noncomputable def kahler392511Frame (t : ℂ) : Frame where
  toFun z := (z.1 + t * star z.2, z.2)
  invFun z := (z.1 - t * star z.2, z.2)
  map_add' a b := by
    ext <;> simp [star_add] <;> ring
  map_smul' c a := by
    ext <;> simp [Complex.real_smul, Complex.conj_ofReal] <;> ring
  left_inv z := by simp
  right_inv z := by simp

/-- The standard form `ω(a, b) = Im(ā₁ b₁ + ā₂ b₂)`. -/
noncomputable def kahler392511Form : Form :=
  LinearMap.mk₂ ℝ (fun a b => (star a.1 * b.1 + star a.2 * b.2).im)
    (fun a a' b => by simp [star_add, add_mul]; ring)
    (fun c a b => by simp [Complex.real_smul, Complex.conj_ofReal, Complex.mul_im]; ring)
    (fun a b b' => by simp [mul_add]; ring)
    (fun c a b => by simp [Complex.real_smul, Complex.mul_im]; ring)

theorem kahler392511_form_apply (a b : V) :
    kahler392511Form a b = (star a.1 * b.1 + star a.2 * b.2).im := rfl

theorem kahler392511_frame_symm (t : ℂ) (z : V) :
    (kahler392511Frame t).symm z = (z.1 - t * star z.2, z.2) := rfl

end OMA.Helpers

open OMA.Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392511.main) := by
  intro h
  have hdiff : ∀ x : OMA.S_mo_392511.V,
      DifferentiableOn ℂ (fun t => kahler392511Frame t x) (Metric.ball 0 1) := by
    intro x
    have : (fun t => kahler392511Frame t x) = fun t => (x.1 + t * star x.2, x.2) := rfl
    rw [this]
    exact ((differentiable_const _).add (differentiable_id.mul (differentiable_const _))).prodMk
      (differentiable_const _) |>.differentiableOn
  have halt : ∀ x, kahler392511Form x x = 0 := by
    intro x
    rw [kahler392511_form_apply]
    simp [Complex.mul_im]
    ring
  have h0 : OMA.S_mo_392511.KahlerAt (kahler392511Frame 0) kahler392511Form := by
    constructor
    · intro x y
      simp only [kahler392511_frame_symm, zero_mul, sub_zero, kahler392511_form_apply]
      simp [Complex.mul_im, Complex.mul_re]
      try ring
    · intro x hx
      simp only [kahler392511_frame_symm, zero_mul, sub_zero, kahler392511_form_apply]
      simp [Complex.mul_im, Complex.mul_re]
      have hx' : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
        by_contra hc
        simp only [not_or, not_not] at hc
        exact hx (Prod.ext hc.1 hc.2)
      rcases hx' with h1 | h1
      · have := Complex.normSq_pos.mpr h1
        rw [Complex.normSq_apply] at this
        nlinarith [Complex.normSq_nonneg x.2, Complex.normSq_apply x.2, mul_self_nonneg x.2.re,
          mul_self_nonneg x.2.im]
      · have := Complex.normSq_pos.mpr h1
        rw [Complex.normSq_apply] at this
        nlinarith [mul_self_nonneg x.1.re, mul_self_nonneg x.1.im]
  obtain ⟨r, hr, hall⟩ := h kahler392511Frame hdiff kahler392511Form halt h0
  set s : ℝ := min r 1 / 2 with hs
  have hs0 : 0 < s := by positivity
  have hsr : s < r := by
    have : min r 1 ≤ r := min_le_left _ _
    linarith
  have hs1 : s < 1 := by
    have : min r 1 ≤ 1 := min_le_right _ _
    linarith
  have hnorm : ‖(s : ℂ) * Complex.I‖ = s := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  have hK := hall ((s : ℂ) * Complex.I) (by rw [hnorm]; exact hs0) (by rw [hnorm]; exact hsr)
    (by rw [hnorm]; exact hs1)
  have hinv := hK.1 ((0 : ℂ), (1 : ℂ)) ((1 : ℂ), (0 : ℂ))
  simp only [kahler392511_frame_symm, kahler392511_form_apply] at hinv
  simp [Complex.mul_im, Complex.mul_re] at hinv
  linarith
