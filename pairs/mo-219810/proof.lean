import OMAStatements.S_mo_219810
import Mathlib

/-! Disproof: a Dirac probability space cannot be pushed forward onto Lebesgue measure on (0,1). -/

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219810.main) := by
  intro h
  obtain ⟨s, φ, _, hmp, _, _⟩ := h Unit (Measure.dirac ()) ℝ (Set.Ioo (0:ℝ) 1) isOpen_Ioo
    (isConnected_Ioo (by norm_num)) (Metric.isBounded_Ioo 0 1) (convex_Ioo 0 1)
    (by simp [Real.volume_Ioo]) (fun _ => (0:ℝ)) (integrable_zero _ _ _)
  have h1 := congrArg (fun m : Measure ℝ => m {s ()}) hmp.map_eq
  rw [Measure.map_apply hmp.measurable (measurableSet_singleton _)] at h1
  have h2 : (volume.restrict (Set.Ioo (0:ℝ) 1)) {s ()} = 0 :=
    Measure.restrict_apply_eq_zero' measurableSet_Ioo |>.mpr (measure_mono_null Set.inter_subset_left Real.volume_singleton)
  rw [h2, Measure.dirac_apply_of_mem (by simp)] at h1
  exact one_ne_zero h1
