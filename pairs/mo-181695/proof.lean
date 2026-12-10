import OMAStatements.S_mo_181695
import Mathlib

/-! Perturbation bound. Since `S v = μ v`, `(R - S) v = R v - μ v`, whose coordinates in the
eigenbasis are `(eig i - μ) ⟪b i, v⟫` (symmetry of `R`). Parseval gives
`∑ i, (eig i - μ)^2 ⟪b i, v⟫^2 = ‖(R - S) v‖^2 ≤ ‖R - S‖^2`, and on `t` each factor
`(eig i - μ)^2` is at least `δ^2`. -/

namespace OMA.Helpers

theorem davis181695_coord {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (R S : E →L[ℝ] E) (hs : R.toLinearMap.IsSymmetric) (b : OrthonormalBasis ι ℝ E)
    (eig : ι → ℝ) (he : ∀ i, R (b i) = eig i • b i) (v : E) (μ : ℝ) (hS : S v = μ • v) (i : ι) :
    inner ℝ (b i) ((R - S) v) = (eig i - μ) * inner ℝ (b i) v := by
  have h1 : inner ℝ (b i) (R v) = eig i * inner ℝ (b i) v := by
    have := hs (b i) v
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [← this, he i, real_inner_smul_left]
  rw [sub_apply, inner_sub_right, h1, hS, real_inner_smul_right]
  ring

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_181695.main := by
  intro E ι _ _ _ R S hs b eig he v μ δ hv hS t hd hg
  set w := (R - S) v
  have hpars : ∑ i, (inner ℝ (b i) w) ^ 2 = ‖w‖ ^ 2 := by
    have := b.sum_inner_mul_inner w w
    rw [real_inner_self_eq_norm_sq] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, real_inner_comm w (b i)]
  have hw : ‖w‖ ≤ ‖R - S‖ := by
    have := (R - S).le_opNorm v
    rwa [hv, mul_one] at this
  have hsum : δ ^ 2 * ∑ i ∈ t, (inner ℝ (b i) v) ^ 2 ≤ ‖R - S‖ ^ 2 := by
    calc δ ^ 2 * ∑ i ∈ t, (inner ℝ (b i) v) ^ 2
        = ∑ i ∈ t, δ ^ 2 * (inner ℝ (b i) v) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ t, (inner ℝ (b i) w) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [davis181695_coord R S hs b eig he v μ hS i, mul_pow]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have := hg i hi
          have h0 : 0 ≤ δ := hd.le
          calc δ ^ 2 ≤ |eig i - μ| ^ 2 := pow_le_pow_left₀ h0 this 2
            _ = (eig i - μ) ^ 2 := sq_abs _
      _ ≤ ∑ i, (inner ℝ (b i) w) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => sq_nonneg _)
      _ = ‖w‖ ^ 2 := hpars
      _ ≤ ‖R - S‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [le_div_iff₀ hd]
  have hnn : 0 ≤ ∑ i ∈ t, (inner ℝ (b i) v) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : (Real.sqrt (∑ i ∈ t, (inner ℝ (b i) v) ^ 2) * δ) ^ 2 ≤ ‖R - S‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnn, mul_comm]; exact hsum
  exact (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) hd.le) (norm_nonneg _)
    two_ne_zero).mp h2
