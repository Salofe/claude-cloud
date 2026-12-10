import OMAStatements.S_mo_85401
import Mathlib

/-!
Proof idea. Take `Ω = {x | 0 < x 0}` (open) and `v = e₁`: the points `l • e₁` have first
coordinate `0`, so the line set is empty. For the inequality take a smooth bump `f` centred at
`2 e₀` with support in the closed unit ball around it, and `u x = f (x / R)`. Its support lies in
`Ω`, `∫ u² = R^d ∫ f²` and `∫ ‖Du‖² = R^(d-2) ∫ ‖Df‖²` (scaling of the Haar integral and the
chain rule). Since `∫ f² > 0`, a large `R` violates any constant `C`.
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_85401.main := by
  intro d hd
  set i0 : Fin d := ⟨0, by omega⟩ with hi0
  set i1 : Fin d := ⟨1, by omega⟩ with hi1
  have hne : i0 ≠ i1 := by simp [hi0, hi1, Fin.ext_iff]
  let Ω : Set (EuclideanSpace ℝ (Fin d)) := {x | 0 < x i0}
  let v : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single i1 1
  have hcont0 : Continuous fun x : (EuclideanSpace ℝ (Fin d)) => x i0 := (EuclideanSpace.proj i0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ).continuous
  refine ⟨Ω, v, isOpen_lt continuous_const hcont0, ?_, ?_, ?_⟩
  · show EuclideanSpace.single i1 (1 : ℝ) ≠ 0
    intro h
    have := congrArg (fun w : EuclideanSpace ℝ (Fin d) => ‖w‖) h
    simp at this
  · have : {l : ℝ | l • v ∈ Ω} = ∅ := by
      ext l
      simp [Ω, v, EuclideanSpace.single, hne]
    rw [this, measure_empty]
    exact ENNReal.zero_lt_top
  rintro ⟨C, hC⟩
  set c : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single i0 2 with hc
  let φ : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set f : (EuclideanSpace ℝ (Fin d)) → ℝ := fun x => φ x with hf
  have hfc : Continuous f := φ.continuous
  have hfdiff : Differentiable ℝ f := (φ.contDiff (n := 1)).differentiable (by simp)
  set P : ℝ := ∫ x, f x ^ 2 with hP
  have hPpos : 0 < P := by
    have h1 : f c = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    refine (hfc.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := c) ?_
      (fun x => sq_nonneg (f x)) (by simp [h1])
    exact φ.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  set K : ℝ := ∫ x, ‖fderiv ℝ f x‖ ^ 2 with hK
  have hK0 : 0 ≤ K := integral_nonneg fun x => by positivity
  set R : ℝ := max 1 ((|C| * K + 1) / P) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hRP : |C| * K + 1 ≤ R * P := by
    have : (|C| * K + 1) / P ≤ R := le_max_right _ _
    rwa [div_le_iff₀ hPpos] at this
  set u : (EuclideanSpace ℝ (Fin d)) → ℝ := fun x => f (R⁻¹ • x) with hu
  have hu_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u :=
    φ.contDiff.comp (contDiff_id.const_smul R⁻¹)
  have hu_supp : HasCompactSupport u :=
    φ.hasCompactSupport.comp_smul (inv_ne_zero hR0.ne')
  have hu_ts : tsupport u ⊆ Ω := by
    have hsub : tsupport u ⊆ {x : (EuclideanSpace ℝ (Fin d)) | R⁻¹ • x ∈ Metric.closedBall c 1} := by
      apply closure_minimal
      · intro x hx
        have hx' : R⁻¹ • x ∈ Function.support f := hx
        have : R⁻¹ • x ∈ tsupport f := subset_tsupport _ hx'
        rw [show tsupport f = Metric.closedBall c φ.rOut from φ.tsupport_eq] at this
        exact this
      · exact Metric.isClosed_closedBall.preimage (continuous_const_smul _)
    intro x hx
    have hx' := hsub hx
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm] at hx'
    have hco := PiLp.norm_apply_le (R⁻¹ • x - c) i0
    have hval : (R⁻¹ • x - c) i0 = R⁻¹ * x i0 - 2 := by
      simp [hc, EuclideanSpace.single]
    rw [hval, Real.norm_eq_abs] at hco
    have h1 : 1 ≤ R⁻¹ * x i0 := by
      have := le_trans hco hx'
      have := (abs_le.mp this).1
      linarith
    show 0 < x i0
    by_contra hneg
    push Not at hneg
    have : R⁻¹ * x i0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hR0.le) hneg
    linarith
  have hineq := hC u hu_smooth hu_supp hu_ts
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hI1 : ∫ x, u x ^ 2 = R ^ d * P := by
    have := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun y => f y ^ 2) hR0.le
    rw [hfin, smul_eq_mul] at this
    exact this
  have hDu : ∀ x, ‖fderiv ℝ u x‖ = R⁻¹ * ‖fderiv ℝ f (R⁻¹ • x)‖ := by
    intro x
    have hd : HasFDerivAt u ((fderiv ℝ f (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
      (hfdiff _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul R⁻¹)
    rw [hd.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR0)]
  have hI2 : ∫ x, ‖fderiv ℝ u x‖ ^ 2 = (R⁻¹) ^ 2 * (R ^ d * K) := by
    have e : (fun x => ‖fderiv ℝ u x‖ ^ 2) =
        fun x => (R⁻¹) ^ 2 * ‖fderiv ℝ f (R⁻¹ • x)‖ ^ 2 := by
      funext x; rw [hDu x]; ring
    rw [e, integral_const_mul]
    congr 1
    have := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun y => ‖fderiv ℝ f y‖ ^ 2) hR0.le
    rw [hfin, smul_eq_mul] at this
    exact this
  rw [hI1, hI2] at hineq
  have hQ : 0 < R ^ (d - 2) := pow_pos hR0 _
  have hRd : R ^ d = R ^ (d - 2) * R ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hlhs : R ^ d * P = R ^ (d - 2) * (R ^ 2 * P) := by rw [hRd]; ring
  have hrhs : C * ((R⁻¹) ^ 2 * (R ^ d * K)) = R ^ (d - 2) * (C * K) := by
    rw [hRd]; field_simp
  rw [hlhs, hrhs] at hineq
  have h2 : R ^ 2 * P ≤ C * K := le_of_mul_le_mul_left hineq hQ
  have hRR : R ≤ R ^ 2 := by nlinarith
  have h3 : R * P ≤ R ^ 2 * P := mul_le_mul_of_nonneg_right hRR hPpos.le
  have h4 : C * K ≤ |C| * K := mul_le_mul_of_nonneg_right (le_abs_self C) hK0
  linarith
