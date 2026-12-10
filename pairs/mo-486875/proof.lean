import OMAStatements.S_mo_486875
import Mathlib

/-!
Proof of the statement for MathOverflow 486875.

With `v = exp ∘ u`: `v' = e^u u'` and `v'' = e^u u'^2 + e^u u''`, so
`v v'' - v'^2 = e^{2u} u'^2 + e^{2u} u'' - e^{2u} u'^2 = e^{2u} u''`.
For `u t = c₁ t + c₀` we have `u'' = 0`, which gives the second claim.
-/

namespace OMA.Helpers

theorem expIdentity486875 (u : ℝ → ℝ) (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (x : ℝ) :
    Real.exp (u x) * deriv (deriv (fun t => Real.exp (u t))) x -
        deriv (fun t => Real.exp (u t)) x ^ 2 =
      Real.exp (u x) ^ 2 * deriv (deriv u) x := by
  have h1 : deriv (fun t => Real.exp (u t)) = fun t => Real.exp (u t) * deriv u t := by
    funext t
    exact (hu t).hasDerivAt.exp.deriv
  have h2 : deriv (fun t => Real.exp (u t) * deriv u t) x =
      Real.exp (u x) * deriv u x * deriv u x + Real.exp (u x) * deriv (deriv u) x := by
    exact ((hu x).hasDerivAt.exp.mul (hu' x).hasDerivAt).deriv
  rw [h1, h2]
  ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_486875.main := by
  refine ⟨OMA.Helpers.expIdentity486875, fun c₀ c₁ x => ?_⟩
  have hu : Differentiable ℝ (fun t : ℝ => c₁ * t + c₀) := by fun_prop
  have hd : deriv (fun t : ℝ => c₁ * t + c₀) = fun _ => c₁ := by
    funext t
    have := ((hasDerivAt_id t).const_mul c₁).add_const c₀
    simpa using this.deriv
  have hu' : Differentiable ℝ (deriv (fun t : ℝ => c₁ * t + c₀)) := by rw [hd]; fun_prop
  have := OMA.Helpers.expIdentity486875 (fun t => c₁ * t + c₀) hu hu' x
  rw [this, hd]
  simp
