import OMAStatements.S_mo_237879
import Mathlib

open KaehlerDifferential in
theorem OMA.solution : type_of% @OMA.S_mo_237879.main := by
  intro A V F _ _ _ _ _ _ act pair geom h w l
  let Z := act.symm (linearMapEquivDerivation ℝ A l)
  let φ : KaehlerDifferential ℝ A →ₗ[A] A :=
    (LinearMap.applyₗ Z) ∘ₗ pair.toLinearMap ∘ₗ geom
  have key : φ = l := by
    apply Derivation.liftKaehlerDifferential_unique
    ext f
    change pair (geom (D ℝ A f)) Z = l (D ℝ A f)
    rw [h f Z]
    simp only [Z, LinearEquiv.apply_symm_apply, linearMapEquivDerivation_apply_apply]
  have := LinearMap.congr_fun key w
  simpa [φ, Module.Dual.eval_apply] using this
