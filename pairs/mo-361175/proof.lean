import OMAStatements.S_mo_361175

open OMA.S_mo_361175 in
open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_361175.main := by
  intro A t
  induction t generalizing A with
  | nil =>
    refine ⟨LinearMap.id, ?_⟩
    intro f a
    rfl
  | cons s t ih =>
    obtain ⟨D, hD⟩ := ih s.2
    let E : s.2 ⊗[ℝ] chain s.2 t →ₗ[ℝ] physical t := TensorProduct.lift D.flip
    let C' : ((A →ₗ[ℝ] ℝ) ⊗[ℝ] (s.1 ⊗[ℝ] s.2)) ⊗[ℝ] chain s.2 t →ₗ[ℝ] A →ₗ[ℝ] (s.1 ⊗[ℝ] physical t) :=
      (TensorProduct.lift (LinearMap.smulRightₗ (R := ℝ) (M := s.1 ⊗[ℝ] physical t) (M₂ := A))) ∘ₗ
        (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id E)) ∘ₗ
        (TensorProduct.map LinearMap.id (TensorProduct.assoc ℝ s.1 s.2 (chain s.2 t)).toLinearMap) ∘ₗ
        (TensorProduct.assoc ℝ (A →ₗ[ℝ] ℝ) (s.1 ⊗[ℝ] s.2) (chain s.2 t)).toLinearMap
    have key : ∀ (f : A →ₗ[ℝ] ℝ) (x : s.1) (b : s.2) (z : chain s.2 t) (a : A),
        C' ((f ⊗ₜ[ℝ] (x ⊗ₜ[ℝ] b)) ⊗ₜ[ℝ] z) a = f a • (x ⊗ₜ[ℝ] D z b) := by
      intro f x b z a
      simp [C', E]
    exact ⟨C', D, hD, key⟩
