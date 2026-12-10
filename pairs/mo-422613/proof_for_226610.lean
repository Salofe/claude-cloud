import OMAStatements.S_mo_422613
import Mathlib

open OMA.S_mo_422613 in
theorem OMA.solution : type_of% @OMA.S_mo_422613.main := by
  intro D _ M1 M0 M2 S _ _ _ _ _ _ _ _ d1 d0 _ hfin hS f _ hf
  let F' : S →ₗ[D] LinearMap.ker d0 := f.codRestrict _ hf
  let G := ((LinearMap.range d1).comap (LinearMap.ker d0).subtype).mkQ ∘ₗ F'
  have hG : ¬ Function.Injective G := fun hinj => hS (Module.Finite.of_injective G hinj)
  obtain ⟨b, hb0, hGb⟩ : ∃ b, b ≠ 0 ∧ G b = 0 := by
    by_contra hne
    push Not at hne
    exact hG ((injective_iff_map_eq_zero G).mpr fun b hb => by_contra fun h => hne b h hb)
  refine ⟨b, hb0, ?_⟩
  have hmem : F' b ∈ (LinearMap.range d1).comap (LinearMap.ker d0).subtype :=
    (Submodule.Quotient.mk_eq_zero _).mp hGb
  rw [Submodule.mem_comap] at hmem
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hmem
  exact ⟨y, hy⟩
