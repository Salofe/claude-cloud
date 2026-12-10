import OMAStatements.S_mo_474198
import Mathlib

namespace OMA.Helpers

open Module

/-- Restriction of a linear map to a complement of its kernel, as an equivalence onto its range. -/
noncomputable def m474RestrEquiv {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (C : Submodule K V)
    (h : IsCompl (LinearMap.ker f) C) : C ≃ₗ[K] LinearMap.range f :=
  (Submodule.quotientEquivOfIsCompl (LinearMap.ker f) C h).symm.trans f.quotKerEquivRange

theorem m474RestrEquiv_apply {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (C : Submodule K V)
    (h : IsCompl (LinearMap.ker f) C) (c : C) :
    (m474RestrEquiv f C h c : W) = f c := rfl

/-- Two linear maps between finite-dimensional spaces with ranges of equal dimension differ by
automorphisms of the source and the target. -/
theorem m474_equiv_of_finrank {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (f g : V →ₗ[K] W) (hr : finrank K (LinearMap.range f) = finrank K (LinearMap.range g)) :
    ∃ (e₁ : W ≃ₗ[K] W) (e₂ : V ≃ₗ[K] V), ∀ v, e₁ (f (e₂ v)) = g v := by
  obtain ⟨Cf, hf⟩ := (LinearMap.ker f).exists_isCompl
  obtain ⟨Cg, hg⟩ := (LinearMap.ker g).exists_isCompl
  obtain ⟨Df, hDf⟩ := (LinearMap.range f).exists_isCompl
  obtain ⟨Dg, hDg⟩ := (LinearMap.range g).exists_isCompl
  have kf := LinearMap.finrank_range_add_finrank_ker f
  have kg := LinearMap.finrank_range_add_finrank_ker g
  have dDf := Submodule.finrank_add_eq_of_isCompl hDf
  have dDg := Submodule.finrank_add_eq_of_isCompl hDg
  let θ : LinearMap.range g ≃ₗ[K] LinearMap.range f := LinearEquiv.ofFinrankEq _ _ hr.symm
  let ψ : LinearMap.ker g ≃ₗ[K] LinearMap.ker f := LinearEquiv.ofFinrankEq _ _ (by omega)
  let δ : Df ≃ₗ[K] Dg := LinearEquiv.ofFinrankEq _ _ (by omega)
  let φ : Cg ≃ₗ[K] Cf :=
    (m474RestrEquiv g Cg hg).trans (θ.trans (m474RestrEquiv f Cf hf).symm)
  let e₂ : V ≃ₗ[K] V := (Submodule.prodEquivOfIsCompl _ _ hg).symm.trans
    ((ψ.prodCongr φ).trans (Submodule.prodEquivOfIsCompl _ _ hf))
  let e₁ : W ≃ₗ[K] W := (Submodule.prodEquivOfIsCompl _ _ hDf).symm.trans
    ((θ.symm.prodCongr δ).trans (Submodule.prodEquivOfIsCompl _ _ hDg))
  refine ⟨e₁, e₂, fun v => ?_⟩
  obtain ⟨⟨k, c⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl _ _ hg).surjective v
  have h2 : e₂ (Submodule.prodEquivOfIsCompl _ _ hg (k, c)) = (ψ k : V) + (φ c : V) := by
    simp [e₂]
  have h3 : f (φ c) = (θ (m474RestrEquiv g Cg hg c) : W) := by
    rw [← m474RestrEquiv_apply f Cf hf]
    simp [φ]
  rw [h2, map_add, LinearMap.mem_ker.mp (ψ k).2, zero_add, h3]
  have h4 : e₁ (θ (m474RestrEquiv g Cg hg c) : W) = (m474RestrEquiv g Cg hg c : W) := by
    simp only [e₁, LinearEquiv.trans_apply]
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
    simp
  rw [h4, m474RestrEquiv_apply, Submodule.coe_prodEquivOfIsCompl', map_add,
    LinearMap.mem_ker.mp k.2, zero_add]

/-- Matrix form of an automorphism of the coordinate space, as a unit. -/
noncomputable def m474Unit {K : Type*} [Field K] {m : ℕ} (e : (Fin m → K) ≃ₗ[K] (Fin m → K)) :
    Matrix.GeneralLinearGroup (Fin m) K where
  val := LinearMap.toMatrix' (e.symm : (Fin m → K) →ₗ[K] (Fin m → K))
  inv := LinearMap.toMatrix' (e : (Fin m → K) →ₗ[K] (Fin m → K))
  val_inv := by
    rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_id]
    congr 1
    ext x
    simp
  inv_val := by
    rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_id]
    congr 1
    ext x
    simp

theorem m474Unit_val {K : Type*} [Field K] {m : ℕ} (e : (Fin m → K) ≃ₗ[K] (Fin m → K)) :
    ((m474Unit e : Matrix.GeneralLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      LinearMap.toMatrix' (e.symm : (Fin m → K) →ₗ[K] (Fin m → K)) := rfl

theorem m474Unit_inv {K : Type*} [Field K] {m : ℕ} (e : (Fin m → K) ≃ₗ[K] (Fin m → K)) :
    ((m474Unit e)⁻¹ : Matrix.GeneralLinearGroup (Fin m) K) =
      (LinearMap.toMatrix' (e : (Fin m → K) →ₗ[K] (Fin m → K)) : Matrix (Fin m) (Fin m) K) := rfl

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_474198.main := by
  intro F _ m n A B
  constructor
  · rintro ⟨P, Q, rfl⟩
    rw [Matrix.rank_mul_eq_left_of_isUnit_det, Matrix.rank_mul_eq_right_of_isUnit_det]
    · exact (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit P⁻¹)
    · exact (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit Q)
  · intro h
    obtain ⟨e₁, e₂, he⟩ := m474_equiv_of_finrank (Matrix.toLin' A) (Matrix.toLin' B) h
    refine ⟨m474Unit e₁, m474Unit e₂.symm, ?_⟩
    apply Matrix.toLin'.injective
    rw [m474Unit_inv, m474Unit_val, LinearEquiv.symm_symm,
      Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    ext v
    simp [← he]
