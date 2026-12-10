import OMAStatements.S_mo_220498
import Mathlib

/-! Write the average as `h⁻¹ (∫₀^{r+h} j u - ∫₀^r j u)`; the fundamental theorem of calculus (the
integrand `j ∘ u` is continuous) gives derivative `h⁻¹ (j u(t+h) - j u(t))`. The integrated equation
rewrites this as `h⁻¹ (∫ f - ∫ A s (u s))`, and splitting `A s = A t + (A s - A t)` with
`∫ A t (u s) = A t (∫ u s)` yields the stated form. -/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_220498.main := by
  intro E F _ _ _ _ _ _ j A u f hc hu hAu hf heq t h hh
  set g : ℝ → F := fun s => j (u s) with hg
  have hG : (fun r => h⁻¹ • (∫ s in r..r+h, j (u s))) =
      fun r => h⁻¹ • ((∫ s in (0 : ℝ)..r+h, g s) - ∫ s in (0 : ℝ)..r, g s) := by
    funext r
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  rw [hG]
  have d1 : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r+h, g s) (g (t + h)) t := by
    exact (hc.integral_hasStrictDerivAt 0 (t + h)).hasDerivAt.comp_add_const t h
  have d2 : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, g s) (g t) t :=
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have d : HasDerivAt (fun r => h⁻¹ • ((∫ s in (0 : ℝ)..r+h, g s) - ∫ s in (0 : ℝ)..r, g s))
      (h⁻¹ • (g (t + h) - g t)) t := (d1.sub d2).const_smul h⁻¹
  refine d.congr_deriv ?_
  have hAt : IntervalIntegrable (fun s => A t (u s)) volume t (t + h) :=
    ⟨(A t).integrable_comp (hu t (t + h)).1, (A t).integrable_comp (hu t (t + h)).2⟩
  have hsplit : (∫ s in t..t+h, (A s - A t) (u s)) =
      (∫ s in t..t+h, A s (u s)) - A t (∫ s in t..t+h, u s) := by
    rw [← (A t).intervalIntegral_comp_comm (hu t (t + h)),
      ← intervalIntegral.integral_sub (hAu t (t + h)) hAt]
    rfl
  have he := heq t (t + h)
  simp only [hg]
  rw [he, hsplit, ContinuousLinearMap.map_smul, smul_sub, smul_sub]
  abel
