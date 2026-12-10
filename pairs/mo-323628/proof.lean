import OMAStatements.S_mo_323628

open OMA.S_mo_323628

namespace OMA.Helpers

theorem navier323628_sub (α : ℝ) (u z : Vec → Vec) (x n τ : Vec)
    (hu : DifferentiableAt ℝ u x) (hz : DifferentiableAt ℝ z x) :
    navier α (u - z) x n τ = navier α u x n τ - navier α z x n τ := by
  have hj : jacobian (u - z) x = jacobian u x - jacobian z x := by
    ext i j
    simp [jacobian, fderiv_sub hu hz]
  simp only [navier, strain, hj, Matrix.transpose_sub, Pi.sub_apply]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, sub_dotProduct,
    smul_dotProduct, add_dotProduct, smul_eq_mul]
  ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_323628.main := by
  intro Ω α n τ u z _ hu hz hU
  have key : ∀ x ∈ frontier Ω,
      (u - z) x ⬝ᵥ n x = -(z x ⬝ᵥ n x) ∧
      navier α (u - z) x (n x) (τ x) = -navier α z x (n x) (τ x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hU x hx
    refine ⟨?_, ?_⟩
    · rw [Pi.sub_apply, sub_dotProduct, h1, zero_sub]
    · rw [OMA.Helpers.navier323628_sub α u z x _ _ (hu x hx) (hz x hx), h2, zero_sub]
  refine ⟨key, ?_⟩
  constructor
  · intro h x hx
    obtain ⟨k1, k2⟩ := key x hx
    obtain ⟨h1, h2⟩ := h x hx
    constructor
    · linarith
    · linarith
  · intro h x hx
    obtain ⟨k1, k2⟩ := key x hx
    obtain ⟨h1, h2⟩ := h x hx
    constructor
    · rw [k1, h1, neg_zero]
    · rw [k2, h2, neg_zero]
