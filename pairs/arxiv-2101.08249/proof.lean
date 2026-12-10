import OMAStatements.S_arxiv_2101_08249
import Mathlib

/-!
Proof idea. For a differentiable convex `f`, the tangent line lies below the graph:
`f z ≥ f x + f'(x) (z - x)` for all `z`, so `z f'(x) - f z ≤ x f'(x) - f x` with equality at
`z = x`. Hence `f*(f'(x)) = x f'(x) - f x` is real, and the quotient equals
`f'(x)/x - f x / x²`. The second term tends to `0` by hypothesis. For the first,
`f'(0)/x ≤ f'(x)/x ≤ (f(2x) - f x)/x² = 4 f(2x)/(2x)² - f x/x²` for `x > 0` (monotone derivative
and the slope bound), and both bounds tend to `0`.
-/

open Filter Topology

namespace OMA.Helpers

theorem legendre2101_tangent {f : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (x z : ℝ) : z * deriv f x - f z ≤ x * deriv f x - f x := by
  rcases lt_trichotomy x z with h | h | h
  · have := hc.deriv_le_slope (Set.mem_univ x) (Set.mem_univ z) h (hd x)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    nlinarith
  · rw [h]
  · have := hc.slope_le_deriv (Set.mem_univ z) (Set.mem_univ x) h (hd x)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    nlinarith

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08249.main := by
  intro f hc hd hlim
  have hleg : ∀ x, OMA.S_arxiv_2101_08249.legendre f (deriv f x) =
      ((x * deriv f x - f x : ℝ) : EReal) := by
    intro x
    apply le_antisymm
    · exact iSup_le fun z => EReal.coe_le_coe_iff.mpr (legendre2101_tangent hc hd x z)
    · exact le_iSup_of_le x le_rfl
  have hfun : (fun x : ℝ => OMA.S_arxiv_2101_08249.legendre f (deriv f x) / ((x ^ 2 : ℝ) : EReal))
      = fun x => (((x * deriv f x - f x) / x ^ 2 : ℝ) : EReal) := by
    funext x; rw [hleg x, EReal.coe_div]
  rw [hfun, ← EReal.coe_zero]
  apply EReal.tendsto_coe.mpr
  -- f'(x)/x → 0
  have hmono : MonotoneOn (deriv f) Set.univ := hc.monotoneOn_deriv fun x _ => hd x
  have hlow : Tendsto (fun x : ℝ => deriv f 0 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun x : ℝ => f (2 * x) / (2 * x) ^ 2) atTop (𝓝 0) :=
    hlim.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hup : Tendsto (fun x : ℝ => 4 * (f (2 * x) / (2 * x) ^ 2) - f x / x ^ 2) atTop (𝓝 0) := by
    simpa using (h2.const_mul 4).sub hlim
  have hder : Tendsto (fun x : ℝ => deriv f x / x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_le_div_of_nonneg_right (hmono (Set.mem_univ 0) (Set.mem_univ x) hx.le) hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have := hc.deriv_le_slope (Set.mem_univ x) (Set.mem_univ (2 * x)) (by linarith) (hd x)
      rw [slope_def_field, show 2 * x - x = x by ring] at this
      have e : 4 * (f (2 * x) / (2 * x) ^ 2) - f x / x ^ 2 = (f (2 * x) - f x) / x / x := by
        field_simp; ring
      rw [e]
      exact div_le_div_of_nonneg_right this hx.le
  have := hder.sub hlim
  simp only [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp
