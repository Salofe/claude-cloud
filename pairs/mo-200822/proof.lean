import OMAStatements.S_mo_200822

open OMA.S_mo_200822 in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_200822.main := by
  intro m n q hn d h p
  have hp : p = ((colorings m n q).filter (agrees d h)).card / ((colorings m n q).card : ℝ≥0∞) := by
    simp only [p, PMF.toOuterMeasure_uniformOfFinset_apply]
    congr 3
    ext x
    simp [Finset.mem_filter]
  refine ⟨hp, ?_⟩
  rw [hp]
  have hc0 : ((colorings m n q).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  constructor
  · intro hpos
    have hne : ((colorings m n q).filter (agrees d h)).card ≠ 0 := by
      intro h0
      rw [h0] at hpos
      simp at hpos
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rw [Finset.mem_filter] at hc
    exact ⟨c, (Finset.mem_filter.mp hc.1).2, hc.2⟩
  · rintro ⟨c, hcl, hca⟩
    have hmem : c ∈ (colorings m n q).filter (agrees d h) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩, hca⟩
    have hpos : 0 < ((colorings m n q).filter (agrees d h)).card := Finset.card_pos.mpr ⟨c, hmem⟩
    apply ENNReal.div_pos
    · exact_mod_cast hpos.ne'
    · exact hc0
