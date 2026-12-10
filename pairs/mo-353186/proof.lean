import OMAStatements.S_mo_353186
import Mathlib

namespace OMA.Helpers.NoDualInfinite

open TensorProduct

theorem fg_range {W : Type} [AddCommGroup W] [Module ℚ W]
    (ev : W →ₗ[ℚ] (ℕ →₀ ℚ) →ₗ[ℚ] ℚ)
    (C : TensorProduct ℚ (ℕ →₀ ℚ) W →ₗ[ℚ] ((ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ)))
    (hC : ∀ v w x, C (v ⊗ₜ[ℚ] w) x = (ev w x) • v) (t : TensorProduct ℚ (ℕ →₀ ℚ) W) :
    ∃ S : Submodule ℚ (ℕ →₀ ℚ), S.FG ∧ ∀ x, C t x ∈ S := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨⊥, Submodule.fg_bot, fun x => by simp⟩
  | tmul v w =>
    refine ⟨Submodule.span ℚ {v}, Submodule.fg_span_singleton v, fun x => ?_⟩
    rw [hC]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  | add a b ha hb =>
    obtain ⟨S, hS, hSa⟩ := ha
    obtain ⟨T, hT, hTb⟩ := hb
    refine ⟨S ⊔ T, Submodule.FG.sup hS hT, fun x => ?_⟩
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup (hSa x) (hTb x)

end OMA.Helpers.NoDualInfinite

open OMA.Helpers.NoDualInfinite in
theorem OMA.solution : type_of% @OMA.S_mo_353186.main := by
  rintro ⟨W, _, _, ev, coev, C, hC, hid⟩
  obtain ⟨S, hS, hmem⟩ := fg_range ev C hC (coev 1)
  have htop : S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have := hmem x
    rwa [hid, LinearMap.id_apply] at this
  have hfin : Module.Finite ℚ (ℕ →₀ ℚ) := ⟨htop ▸ hS⟩
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ))
  exact not_finite ℕ
