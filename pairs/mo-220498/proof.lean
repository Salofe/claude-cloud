import OMAStatements.S_mo_220498
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_220498.main := by
  intro E F _ _ _ _ _ _ j A u f hju hu hAu hf heq t h hh
  set g : ℝ → F := fun s => j (u s) with hgdef
  have hgc : Continuous g := hju
  have hG : ∀ x, HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, g s) (g x) x :=
    fun x => (hgc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hΦ : (fun r => ∫ s in r..r + h, g s) =
      fun r => (∫ s in (0 : ℝ)..r + h, g s) - ∫ s in (0 : ℝ)..r, g s := by
    funext r
    rw [intervalIntegral.integral_interval_sub_left (hgc.intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _)]
  have hD : HasDerivAt (fun r => ∫ s in r..r + h, g s) (g (t + h) - g t) t := by
    rw [hΦ]
    have h1 : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r + h, g s) (g (t + h)) t := by
      exact HasDerivAt.comp_add_const t h (hG (t + h))
    exact h1.sub (hG t)
  have hD' := hD.const_smul h⁻¹
  refine hD'.congr_deriv ?_
  have hv := heq t (t + h)
  have hAt : IntervalIntegrable (fun s => A t (u s)) volume t (t + h) :=
    ⟨(A t).integrable_comp (hu t (t + h)).1, (A t).integrable_comp (hu t (t + h)).2⟩
  have hsplit : (∫ s in t..t + h, (A s - A t) (u s)) =
      (∫ s in t..t + h, A s (u s)) - A t (∫ s in t..t + h, u s) := by
    simp only [ContinuousLinearMap.sub_apply]
    rw [intervalIntegral.integral_sub (hAu t (t + h)) hAt,
      (A t).intervalIntegral_comp_comm (hu t (t + h))]
  show h⁻¹ • (j (u (t + h)) - j (u t)) = _
  rw [hv, hsplit, map_smul]
  simp only [smul_sub]
  abel
