import OMAStatements.S_mo_86419

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_86419.main := by
  intro V W _ _ _ _
  let φ : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun x => ⇑x
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  let Φ := SymmetricAlgebra.lift φ
  let B : (V → ℝ) →ₗ[ℝ] W →ₗ[ℝ] (V → W) :=
    LinearMap.mk₂ ℝ (fun s ω => fun a => s a • ω)
      (fun s t ω => by funext a; simp [add_smul])
      (fun c s ω => by funext a; simp [smul_smul])
      (fun s ω ω' => by funext a; simp [smul_add])
      (fun c s ω => by funext a; simp [smul_smul, mul_comm])
  refine ⟨TensorProduct.lift (B ∘ₗ Φ.toLinearMap), fun i x ω a => ?_⟩
  simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_prod,
    SymmetricAlgebra.lift_ι_apply, B, LinearMap.mk₂_apply, Φ]
  congr 1
  rw [Finset.prod_apply]
  rfl
