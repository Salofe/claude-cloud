import OMAStatements.S_mo_467110
import Mathlib

/-! Drift `μ = |·|` (1-Lipschitz). Flow: `Φ t x = x * exp t` for `x ≥ 0` and `x * exp (-t)` for
`x < 0`; it solves `Φ t x = x + ∫₀ᵗ |Φ s x| ds`. For `t > 0` its right slope at `0` is `exp t`
and its left slope is `exp (-t)`, which differ, so `Φ t` is not differentiable at `0`. -/

namespace OMA.Helpers

open Asymptotics Topology Filter

noncomputable def flow467110 (t x : ℝ) : ℝ := if 0 ≤ x then x * Real.exp t else x * Real.exp (-t)

theorem flow467110_int (t x : ℝ) :
    flow467110 t x = x + ∫ s in (0 : ℝ)..t, |flow467110 s x| := by
  by_cases hx : 0 ≤ x
  · have : ∀ s, |flow467110 s x| = x * Real.exp s := by
      intro s; simp only [flow467110, if_pos hx]
      exact abs_of_nonneg (mul_nonneg hx (Real.exp_pos s).le)
    simp only [this, intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
    simp only [flow467110, if_pos hx]; ring
  · have hx' : x < 0 := lt_of_not_ge hx
    have : ∀ s, |flow467110 s x| = -x * Real.exp (-s) := by
      intro s; simp only [flow467110, if_neg hx]
      rw [abs_of_neg (mul_neg_of_neg_of_pos hx' (Real.exp_pos _))]; ring
    simp only [this, intervalIntegral.integral_const_mul]
    have hi : ∫ s in (0:ℝ)..t, Real.exp (-s) = 1 - Real.exp (-t) := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := t) (fun s => Real.exp s)
      rw [this, integral_exp, neg_zero, Real.exp_zero]
    rw [hi]; simp only [flow467110, if_neg hx]; ring

theorem flow467110_notDiff (t : ℝ) (ht : 0 < t) : ¬ DifferentiableAt ℝ (flow467110 t) 0 := by
  intro hd
  have hderiv := hd.hasDerivAt
  set d := deriv (flow467110 t) 0
  -- right: slope exp t ; left: slope exp (-t)
  have hR : HasDerivWithinAt (flow467110 t) (Real.exp t) (Set.Ici 0) 0 := by
    have : HasDerivWithinAt (fun x : ℝ => x * Real.exp t) (Real.exp t) (Set.Ici 0) 0 := by
      simpa using (hasDerivAt_mul_const (Real.exp t)).hasDerivWithinAt (s := Set.Ici (0:ℝ)) (x := 0)
    refine this.congr (fun y hy => ?_) ?_
    · simp only [flow467110, if_pos (Set.mem_Ici.mp hy)]
    · simp [flow467110]
  have hL : HasDerivWithinAt (flow467110 t) (Real.exp (-t)) (Set.Iic 0) 0 := by
    have : HasDerivWithinAt (fun x : ℝ => x * Real.exp (-t)) (Real.exp (-t)) (Set.Iic 0) 0 := by
      simpa using (hasDerivAt_mul_const (Real.exp (-t))).hasDerivWithinAt (s := Set.Iic (0:ℝ)) (x := 0)
    refine this.congr (fun y hy => ?_) ?_
    · by_cases hy0 : 0 ≤ y
      · have : y = 0 := le_antisymm (Set.mem_Iic.mp hy) hy0
        subst this; simp [flow467110]
      · simp only [flow467110, if_neg hy0]
    · simp [flow467110]
  have h1 := (uniqueDiffOn_Ici (0:ℝ) 0 Set.self_mem_Ici).eq_deriv _ (hderiv.hasDerivWithinAt) hR
  have h2 := (uniqueDiffOn_Iic (0:ℝ) 0 Set.self_mem_Iic).eq_deriv _ (hderiv.hasDerivWithinAt) hL
  have : Real.exp t = Real.exp (-t) := h1.symm.trans h2
  have := Real.exp_injective this
  linarith

end OMA.Helpers

open OMA.Helpers Asymptotics Topology in
theorem OMA.solution : type_of% @OMA.S_mo_467110.main := by
  refine ⟨fun x => |x|, flow467110, ?_, flow467110_int, fun t ht => flow467110_notDiff t ht, ?_⟩
  · exact LipschitzWith.of_dist_le_mul fun x y => by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      exact abs_abs_sub_abs_le_abs_sub x y
  · intro t ht ⟨d, hd⟩
    apply flow467110_notDiff t ht
    have h' : HasDerivAt (flow467110 t) d 0 :=
      hasDerivAt_iff_isLittleO.mpr (by simpa only [smul_eq_mul] using hd)
    exact h'.differentiableAt
