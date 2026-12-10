import OMAStatements.S_arxiv_1908_10766
import Mathlib

/-!
Proof of the statement for arXiv 1908.10766 (the polar map `(r, θ) ↦ (√(r² - ε), θ)` preserves
area on open sets outside the disc of radius `√ε`).

An open set disjoint from the open disc is disjoint from its closure, so every point of `U`
has `‖x‖² > ε`. There `Φ ε x = √g(x) • x` with `g(x) = 1 - ε / ‖x‖²`, whose derivative is
`v ↦ √g • v + (ε / (√g ‖x‖⁴)) ⟪x, v⟫ • x`. In the standard basis of the plane its matrix is
`√g I + K x xᵀ` with `K = ε / (√g ‖x‖⁴)`, of determinant `g + √g K ‖x‖² = 1 - ε/‖x‖² + ε/‖x‖² = 1`.
`Φ ε` is injective on `U` (it preserves directions and `r ↦ √(r² - ε)` is injective), so the
change-of-variables formula gives `vol (Φ ε '' U) = ∫ over U of |det| = vol U`.
-/

namespace OMA.Helpers

open OMA.S_arxiv_1908_10766

abbrev Pl1908 := EuclideanSpace ℝ (Fin 2)

/-- The scalar factor, written without the norm. -/
noncomputable def gg1908 (ε : ℝ) (x : Pl1908) : ℝ := 1 - ε * (‖x‖ ^ 2)⁻¹

theorem phi_eq1908 (ε : ℝ) (x : Pl1908) (hx : x ≠ 0) :
    Φ ε x = Real.sqrt (gg1908 ε x) • x := by
  unfold Φ gg1908
  congr 1
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [show (1 : ℝ) - ε * (‖x‖ ^ 2)⁻¹ = (‖x‖ ^ 2 - ε) / ‖x‖ ^ 2 by field_simp,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq hn.le]

/-- The candidate derivative. -/
noncomputable def LL1908 (ε : ℝ) (x : Pl1908) : Pl1908 →L[ℝ] Pl1908 :=
  Real.sqrt (gg1908 ε x) • ContinuousLinearMap.id ℝ Pl1908 +
    ((ε / (Real.sqrt (gg1908 ε x) * ‖x‖ ^ 4)) • innerSL ℝ x).smulRight x

theorem hasDeriv1908 (ε : ℝ) (x : Pl1908) (hε : 0 < ε) (hx : ε < ‖x‖ ^ 2) :
    HasFDerivAt (Φ ε) (LL1908 ε x) x := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; norm_num at hx; linarith
  have hs : 0 < ‖x‖ ^ 2 := by positivity
  have hg : 0 < gg1908 ε x := by
    unfold gg1908
    rw [sub_pos, ← div_eq_mul_inv, div_lt_one hs]; exact hx
  have h1 : HasFDerivAt (fun y : Pl1908 => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := ((hasDerivAt_inv hs.ne').comp_hasFDerivAt x h1).const_mul ε
  have h3 := h2.const_sub 1
  have h4 := h3.sqrt hg.ne'
  have h5 := h4.smul (hasFDerivAt_id x)
  have hev : (fun y => Real.sqrt (gg1908 ε y) • y) =ᶠ[nhds x] Φ ε := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
    exact (phi_eq1908 ε y hy).symm
  refine (HasFDerivAt.congr_of_eventuallyEq ?_ hev.symm)
  have e : (fun y : Pl1908 => Real.sqrt (gg1908 ε y) • y) =
      ((fun y => Real.sqrt (1 - ε * ((fun y => y⁻¹) ∘ fun y : Pl1908 => ‖y‖ ^ 2) y)) • id) := by
    funext y; rfl
  rw [e]
  refine h5.congr_fderiv ?_
  have hq : 0 < Real.sqrt (gg1908 ε x) := Real.sqrt_pos.2 hg
  have hq' : Real.sqrt (1 - ε * ((fun y => y⁻¹) ∘ fun y : Pl1908 => ‖y‖ ^ 2) x) =
      Real.sqrt (gg1908 ε x) := rfl
  rw [hq']
  ext v i
  simp only [LL1908, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul',
    ContinuousLinearMap.coe_id', ContinuousLinearMap.smulRight_apply, Pi.smul_apply,
    innerSL_apply_apply, id, ContinuousLinearMap.neg_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp
  simp only [Pi.mul_apply, Pi.ofNat_apply, innerSL_apply_apply]
  ring

theorem det1908 (ε : ℝ) (x : Pl1908) (hε : 0 < ε) (hx : ε < ‖x‖ ^ 2) :
    (LL1908 ε x).det = 1 := by
  have hs : 0 < ‖x‖ ^ 2 := by linarith
  have hg : 0 < gg1908 ε x := by
    unfold gg1908
    rw [sub_pos, ← div_eq_mul_inv, div_lt_one hs]; exact hx
  have hq : 0 < Real.sqrt (gg1908 ε x) := Real.sqrt_pos.2 hg
  have hq2 : Real.sqrt (gg1908 ε x) ^ 2 = 1 - ε / ‖x‖ ^ 2 := by
    rw [Real.sq_sqrt hg.le, gg1908, div_eq_mul_inv]
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  set b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, LL1908, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_id',
    ContinuousLinearMap.smulRight_apply, Pi.smul_apply, innerSL_apply_apply, id,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp [EuclideanSpace.inner_single_right]
  have hN : 0 < ‖x‖ := by
    rcases (norm_nonneg x).lt_or_eq with h | h
    · exact h
    · rw [← h] at hs; norm_num at hs
  set q := Real.sqrt (gg1908 ε x)
  have hK : q * (ε / (q * ‖x‖ ^ 4)) = ε / ‖x‖ ^ 4 := by field_simp
  calc (q + ε / (q * ‖x‖ ^ 4) * x 0 * x 0) * (q + ε / (q * ‖x‖ ^ 4) * x 1 * x 1) -
        ε / (q * ‖x‖ ^ 4) * x 1 * x 0 * (ε / (q * ‖x‖ ^ 4) * x 0 * x 1)
      = q ^ 2 + q * (ε / (q * ‖x‖ ^ 4)) * (x 0 ^ 2 + x 1 ^ 2) := by ring
    _ = (1 - ε / ‖x‖ ^ 2) + ε / ‖x‖ ^ 4 * ‖x‖ ^ 2 := by rw [hq2, hK, ← hn]
    _ = 1 := by field_simp; ring

theorem outside1908 (ε : ℝ) (U : Set Pl1908) (hε : 0 < ε) (hU : IsOpen U)
    (hd : Disjoint U (Metric.ball 0 (Real.sqrt ε))) (x : Pl1908) (hxU : x ∈ U) : ε < ‖x‖ ^ 2 := by
  have hd' := hd.closure_right hU
  rw [closure_ball _ (Real.sqrt_pos.2 hε).ne'] at hd'
  have hx : x ∉ Metric.closedBall (0 : Pl1908) (Real.sqrt ε) := fun h => hd'.ne_of_mem hxU h rfl
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have := pow_lt_pow_left₀ hx (Real.sqrt_nonneg ε) (by norm_num : (2 : ℕ) ≠ 0)
  rwa [Real.sq_sqrt hε.le] at this

theorem norm_phi1908 (ε : ℝ) (x : Pl1908) (hε : 0 < ε) (hx : ε < ‖x‖ ^ 2) :
    ‖Φ ε x‖ = Real.sqrt (‖x‖ ^ 2 - ε) := by
  have hn : 0 < ‖x‖ := by
    by_contra h; push Not at h
    have : ‖x‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [this] at hx; nlinarith [hx, sq_nonneg ε]
  unfold Φ
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hn.le)]
  field_simp

theorem injOn1908 (ε : ℝ) (U : Set Pl1908) (hε : 0 < ε) (hU : ∀ x ∈ U, ε < ‖x‖ ^ 2) : Set.InjOn (Φ ε) U := by
  intro x hx y hy hxy
  have hnx := norm_phi1908 ε x hε (hU x hx)
  have hny := norm_phi1908 ε y hε (hU y hy)
  have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
    have h1 : Real.sqrt (‖x‖ ^ 2 - ε) = Real.sqrt (‖y‖ ^ 2 - ε) := by rw [← hnx, ← hny, hxy]
    have h2 : Real.sqrt (‖x‖ ^ 2 - ε) ^ 2 = Real.sqrt (‖y‖ ^ 2 - ε) ^ 2 := by rw [h1]
    rw [Real.sq_sqrt (by linarith [hU x hx]), Real.sq_sqrt (by linarith [hU y hy])] at h2
    linarith
  have hn : ‖x‖ = ‖y‖ := by
    have := (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).1 hsq; exact this
  have hpos : 0 < Real.sqrt (‖x‖ ^ 2 - ε) / ‖x‖ := by
    have : 0 < ‖x‖ ^ 2 - ε := by linarith [hU x hx]
    have hx0 : 0 < ‖x‖ := by
      by_contra h; push Not at h
      have : ‖x‖ = 0 := le_antisymm h (norm_nonneg _)
      have := hU x hx; rw [‹‖x‖ = 0›] at this; nlinarith [sq_nonneg ε]
    positivity
  unfold Φ at hxy
  rw [← hn] at hxy
  exact smul_right_injective _ hpos.ne' hxy

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_10766.main := by
  intro ε U hε hU hd
  have hout := outside1908 ε U hε hU hd
  rw [← MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image (μ := MeasureTheory.volume)
    hU.measurableSet (fun x hx => (hasDeriv1908 ε x hε (hout x hx)).hasFDerivWithinAt)
    (injOn1908 ε U hε hout)]
  rw [MeasureTheory.setLIntegral_congr_fun hU.measurableSet
    (fun x hx => by rw [det1908 ε x hε (hout x hx)])]
  simp
