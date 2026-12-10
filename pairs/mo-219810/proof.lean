import OMAStatements.S_mo_219810
import Mathlib

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219810.main) := by
  intro h
  have hvol : volume (Set.Ioo (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioo]
  obtain ⟨s, φ, _, hmp, _, _⟩ := h Unit (Measure.dirac ()) ℝ (Set.Ioo 0 1) isOpen_Ioo
    (isConnected_Ioo (by norm_num)) (Metric.isBounded_Ioo 0 1) (convex_Ioo 0 1) hvol (fun _ => 0)
    (integrable_zero _ _ _)
  have hmap := hmp.map_eq
  rw [Measure.map_dirac' hmp.measurable] at hmap
  have h1 : Measure.dirac (s ()) {s ()} = 1 := by simp
  have h2 : (volume.restrict (Set.Ioo (0 : ℝ) 1)) {s ()} = 0 := by
    apply le_antisymm _ zero_le
    calc (volume.restrict (Set.Ioo (0 : ℝ) 1)) {s ()} ≤ volume {s ()} :=
          Measure.restrict_apply_le _ _
      _ = 0 := Real.volume_singleton
  rw [hmap, h2] at h1
  exact zero_ne_one h1
