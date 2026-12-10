import OMAStatements.S_mo_195892
import Mathlib

/-! Take `f v` to be the indicator of the singleton `{v}`: it is measurable, bounded by 0 and 1, and
has integral `μ {v} = 0`. Its pointwise supremum over `v ∈ V` is the indicator of `V`, which is not
measurable because `V` is not; the positive set of that indicator is `V` itself. -/

open MeasureTheory Set

namespace OMA.Helpers

theorem indicator_sup195892 {Ω : Type} (V : Set Ω) (hne : V.Nonempty) (x : Ω) :
    IsLUB (Set.range (fun v : V => ({(v : Ω)} : Set Ω).indicator (fun _ => (1 : ℝ)) x))
      (V.indicator (fun _ => (1 : ℝ)) x) := by
  by_cases hx : x ∈ V
  · rw [Set.indicator_of_mem hx]
    refine ⟨?_, fun b hb => hb ⟨⟨x, hx⟩, by simp⟩⟩
    rintro _ ⟨v, rfl⟩
    by_cases h : x = v
    · simp [h]
    · simp [Set.indicator_of_notMem (show x ∉ ({(v : Ω)} : Set Ω) from h)]
  · rw [Set.indicator_of_notMem hx]
    obtain ⟨w, hw⟩ := hne
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨v, rfl⟩
      have : x ≠ v := fun h => hx (h ▸ v.2)
      simp [Set.indicator_of_notMem (show x ∉ ({(v : Ω)} : Set Ω) from this)]
    · have hxw : x ≠ w := fun h => hx (h ▸ hw)
      have := hb ⟨⟨w, hw⟩, rfl⟩
      simpa [Set.indicator_of_notMem (show x ∉ ({w} : Set Ω) from hxw)] using this

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_195892.main := by
  intro Ω _ _ μ _ _ V hV
  have hne : V.Nonempty := by
    rcases Set.eq_empty_or_nonempty V with h | h
    · exact absurd (h ▸ MeasurableSet.empty) hV
    · exact h
  refine ⟨fun v => ({(v : Ω)} : Set Ω).indicator (fun _ => (1 : ℝ)),
    V.indicator (fun _ => (1 : ℝ)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact measurable_const.indicator (measurableSet_singleton _)
  · intro v x
    by_cases h : x ∈ ({(v : Ω)} : Set Ω) <;> simp [h]
  · intro v
    rw [integral_indicator (measurableSet_singleton _)]
    simp [measure_singleton]
  · intro x
    exact OMA.Helpers.indicator_sup195892 V hne x
  · intro hm
    apply hV
    have : V = V.indicator (fun _ => (1 : ℝ)) ⁻¹' {1} := by
      ext x; by_cases hx : x ∈ V <;> simp [hx]
    rw [this]
    exact hm (measurableSet_singleton _)
  · have : {x | 0 < V.indicator (fun _ => (1 : ℝ)) x} = V := by
      ext x; by_cases hx : x ∈ V <;> simp [hx]
    rw [this]; exact hV
