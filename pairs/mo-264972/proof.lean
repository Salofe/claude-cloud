import OMAStatements.S_mo_264972

open MeasureTheory

namespace OMA.Helpers

theorem gp264972_not_cont (y : ℝ → ℝ) (hy : Continuous y) (c : ℝ) :
    ¬ Continuous (fun t => y t + (if c = t then (1 : ℝ) else 0)) := by
  intro h
  have hd : Continuous (fun t => (if c = t then (1 : ℝ) else 0)) := by
    have := h.sub hy
    convert this using 1
    funext t; simp
  have hopen : IsOpen ((fun t => (if c = t then (1 : ℝ) else 0)) ⁻¹' Set.Ioi (1 / 2)) :=
    isOpen_Ioi.preimage hd
  have hset : (fun t => (if c = t then (1 : ℝ) else 0)) ⁻¹' Set.Ioi (1 / 2) = {c} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_singleton_iff]
    by_cases h : c = t
    · subst h; simp; norm_num
    · simp [h, Ne.symm h]
  rw [hset] at hopen
  exact not_isOpen_singleton c hopen

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_264972.main := by
  intro Ω _ μ _ T hT hd Y hm hc
  refine ⟨fun t w => Y t w + (if T w = t then (1 : ℝ) else 0), ?_, ?_, ?_, ?_⟩
  · intro t
    refine (hm t).add (Measurable.ite ?_ measurable_const measurable_const)
    exact hT (measurableSet_singleton t)
  · intro t
    filter_upwards [hd t] with w hw
    simp [hw]
  · intro n s
    apply Measure.map_congr
    have hall : ∀ᵐ w ∂μ, ∀ i : Fin n, T w ≠ s i := ae_all_iff.2 (fun i => hd (s i))
    filter_upwards [hall] with w hw
    funext i
    simp [hw i]
  · filter_upwards [hc] with w hw
    exact OMA.Helpers.gp264972_not_cont (fun t => Y t w) hw (T w)
