import OMAStatements.S_mo_240051

namespace OMA.Helpers

open MeasureTheory Set

abbrev mo240051I := Set.Icc (0 : ℝ) 1

theorem mo240051_fin (A : Set mo240051I) :
    volume ((fun x : mo240051I => (x : ℝ)) '' A) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (b := volume (Icc (0 : ℝ) 1))
  · rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  · apply measure_mono
    rintro _ ⟨x, -, rfl⟩
    exact x.2

end OMA.Helpers

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_240051.main := by
  refine ⟨fun f g => ENNReal.toReal_nonneg, fun f g => ⟨fun h => ?_, fun h => ?_⟩,
    fun f g => ?_, fun f g k => ?_⟩
  · by_contra hne
    obtain ⟨x0, hx0⟩ : ∃ x0, f x0 ≠ g x0 := by
      by_contra hall
      push Not at hall
      exact hne (Homeomorph.ext hall)
    have hopen : IsOpen {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x} :=
      isOpen_ne_fun f.continuous g.continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x0 hx0
    have hx0' := x0.2
    set lo := max 0 ((x0 : ℝ) - ε)
    set hi := min 1 ((x0 : ℝ) + ε)
    have hlohi : lo < hi := by
      simp only [lo, hi, max_lt_iff, lt_min_iff]
      refine ⟨⟨by norm_num, ?_⟩, ?_, by linarith⟩
      · linarith [hx0'.2]
      · linarith [hx0'.1]
    have hsub : Ioo lo hi ⊆ (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
        {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x} := by
      intro y hy
      have hy0 : 0 ≤ y := le_trans (le_max_left _ _) hy.1.le
      have hy1 : y ≤ 1 := le_trans hy.2.le (min_le_left _ _)
      refine ⟨⟨y, hy0, hy1⟩, hball ?_, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor
      · linarith [le_max_right 0 ((x0 : ℝ) - ε), hy.1]
      · linarith [min_le_right 1 ((x0 : ℝ) + ε), hy.2]
    have hpos : 0 < volume ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
        {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x}) := by
      apply lt_of_lt_of_le _ (measure_mono hsub)
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    unfold OMA.S_mo_240051.d at h
    rw [ENNReal.toReal_eq_zero_iff] at h
    rcases h with h | h
    · rw [h] at hpos; exact lt_irrefl _ hpos
    · exact OMA.Helpers.mo240051_fin _ h
  · subst h
    simp [OMA.S_mo_240051.d]
  · unfold OMA.S_mo_240051.d
    congr 3
    ext x
    exact ne_comm
  · unfold OMA.S_mo_240051.d
    rw [← ENNReal.toReal_add (OMA.Helpers.mo240051_fin _) (OMA.Helpers.mo240051_fin _)]
    apply ENNReal.toReal_mono
    · exact ENNReal.add_ne_top.mpr ⟨OMA.Helpers.mo240051_fin _, OMA.Helpers.mo240051_fin _⟩
    · apply le_trans (measure_mono _) (measure_union_le _ _)
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxg : f x = g x
      · right
        refine ⟨x, ?_, rfl⟩
        show g x ≠ k x
        rw [← hxg]; exact hx
      · left
        exact ⟨x, hxg, rfl⟩
