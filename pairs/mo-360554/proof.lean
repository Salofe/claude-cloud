import OMAStatements.S_mo_360554
import Mathlib

open MeasureTheory

namespace OMA.Helpers

theorem mo360554_embed (k : ℕ) :
    MeasurableEmbedding (fun x : Fin k → ℝ => (⟨k, x⟩ : OMA.S_mo_360554.Config)) where
  injective := fun x y hxy => by simpa using hxy
  measurable := by
    intro S hS
    exact (MeasurableSpace.measurableSet_iInf.mp hS) k
  measurableSet_image' := by
    intro s hs
    refine MeasurableSpace.measurableSet_iInf.mpr fun a => ?_
    show MeasurableSet ((fun y : Fin a → ℝ => (⟨a, y⟩ : OMA.S_mo_360554.Config)) ⁻¹' _)
    by_cases h : a = k
    · subst h
      have e : ((fun y : Fin a → ℝ => (⟨a, y⟩ : OMA.S_mo_360554.Config)) ⁻¹'
          ((fun x : Fin a → ℝ => (⟨a, x⟩ : OMA.S_mo_360554.Config)) '' s)) = s := by
        ext x
        simp
      rw [e]
      exact hs
    · have e : ((fun y : Fin a → ℝ => (⟨a, y⟩ : OMA.S_mo_360554.Config)) ⁻¹' ((fun x : Fin k → ℝ => (⟨k, x⟩ : OMA.S_mo_360554.Config)) '' s)) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro y _ hxy
        exact h (congrArg Sigma.fst hxy).symm
      rw [e]
      exact MeasurableSet.empty

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_360554.main := by
  intro r T τ n _ _
  unfold OMA.S_mo_360554.scanMeasure
  rw [Measure.sum_apply_of_countable]
  refine tsum_congr fun k => ?_
  rw [Measure.smul_apply, (mo360554_embed k).map_apply, smul_eq_mul]
  rfl
