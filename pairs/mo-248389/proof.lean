import OMAStatements.S_mo_248389

namespace OMA.Helpers

open MeasureTheory

theorem m248_std : @StandardBorelSpace ℝ (borel ℝ) := (inferInstance : StandardBorelSpace ℝ)

theorem m248_eq (F : MeasurableSpace ℝ) (hF : F ≤ borel ℝ)
    (hcg : @MeasurableSpace.CountablyGenerated ℝ F)
    (hsing : @MeasurableSingletonClass ℝ F) : F = borel ℝ := by
  have hid : @Measurable ℝ ℝ (borel ℝ) F id := fun s hs => hF s hs
  have hsep : @MeasurableSpace.CountablySeparated ℝ F := by
    let _ := F; infer_instance
  have := @Measurable.map_measurableSpace_eq ℝ ℝ (borel ℝ) m248_std F hsep id hid
    Function.surjective_id
  rw [MeasurableSpace.map_id] at this
  exact this.symm

theorem m248_int (f : ℝ → ENNReal) (hf : Measurable f) (hint : (∫⁻ x, f x) = 1) :
    (Integrable (fun x ↦ -Real.log (f x).toReal) (volume.withDensity f) ↔
      Integrable (fun x ↦ (f x).toReal * Real.log (f x).toReal) volume) := by
  have hlt : ∀ᵐ x ∂(volume : Measure ℝ), f x < ⊤ :=
    ae_lt_top hf (by rw [hint]; exact ENNReal.one_ne_top)
  rw [integrable_withDensity_iff_integrable_smul' hf hlt]
  have : (fun x => (f x).toReal • -Real.log (f x).toReal) =
      fun x => -((f x).toReal * Real.log (f x).toReal) := by
    funext x; rw [smul_eq_mul]; ring
  rw [this]
  exact ⟨fun h => by simpa using h.neg, fun h => h.neg⟩

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_248389.main := fun F G hF hG hFc hGc hFs hGs f hf hint =>
  ⟨OMA.Helpers.m248_eq F hF hFc hFs, OMA.Helpers.m248_eq G hG hGc hGs,
    OMA.Helpers.m248_int f hf hint⟩
