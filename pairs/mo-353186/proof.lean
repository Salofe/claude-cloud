import OMAStatements.S_mo_353186
import Mathlib

open scoped TensorProduct

namespace OMA.Helpers

theorem mo353186_finite {W : Type} [AddCommGroup W] [Module ℚ W]
    (ev : W →ₗ[ℚ] (ℕ →₀ ℚ) →ₗ[ℚ] ℚ)
    (C : TensorProduct ℚ (ℕ →₀ ℚ) W →ₗ[ℚ] ((ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ)))
    (hC : ∀ v w x, C (v ⊗ₜ[ℚ] w) x = (ev w x) • v) (t : TensorProduct ℚ (ℕ →₀ ℚ) W) :
    ∃ T : Finset ℕ, ∀ x, C t x ∈ Finsupp.supported ℚ ℚ (T : Set ℕ) := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun x => by simp⟩
  | tmul v w =>
    refine ⟨v.support, fun x => ?_⟩
    rw [hC]
    exact Submodule.smul_mem _ _ (Finsupp.mem_supported_support ℚ v)
  | add t1 t2 ih1 ih2 =>
    obtain ⟨T1, h1⟩ := ih1
    obtain ⟨T2, h2⟩ := ih2
    refine ⟨T1 ∪ T2, fun x => ?_⟩
    rw [map_add, LinearMap.add_apply]
    apply Submodule.add_mem
    · exact Finsupp.supported_mono (by simp) (h1 x)
    · exact Finsupp.supported_mono (by simp) (h2 x)

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_353186.main := by
  rintro ⟨W, _, _, ev, coev, C, hC, hid⟩
  obtain ⟨T, hT⟩ := mo353186_finite ev C hC (coev 1)
  set N := T.sup id + 1 with hN
  have hmem := hT (Finsupp.single N 1)
  rw [hid, LinearMap.id_apply, Finsupp.mem_supported] at hmem
  have hNT : N ∈ T := by
    apply hmem
    simp
  have : N ≤ T.sup id := Finset.le_sup (f := id) hNT
  omega
