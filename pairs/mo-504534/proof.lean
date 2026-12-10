import OMAStatements.S_mo_504534
import Mathlib

namespace OMA.Helpers

open Set Metric

theorem m504_set (r : ℝ) (hr : 0 < r) (hr2 : r < 1 / 2) :
    {x ∈ Ioo (0 : ℝ) 1 | 0 < infDist x (frontier (Ioo (0 : ℝ) 1)) ∧
        infDist x (frontier (Ioo (0 : ℝ) 1)) < r} = Ioo 0 r ∪ Ioo (1 - r) 1 := by
  rw [frontier_Ioo (by norm_num : (0 : ℝ) < 1)]
  have hne : ({0, 1} : Set ℝ).Nonempty := ⟨0, by simp⟩
  have hcl : IsClosed ({0, 1} : Set ℝ) := (Set.toFinite _).isClosed
  ext x
  simp only [mem_ofPred_eq, mem_Ioo, mem_union]
  rw [← hcl.notMem_iff_infDist_pos hne, infDist_lt_iff hne]
  simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    Real.dist_eq]
  constructor
  · rintro ⟨⟨h0, h1⟩, -, h | h⟩
    · left; exact ⟨h0, by rw [sub_zero, abs_of_pos h0] at h; exact h⟩
    · right; refine ⟨?_, h1⟩
      rw [abs_of_neg (by linarith)] at h; linarith
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · refine ⟨⟨h0, by linarith⟩, ?_, Or.inl ?_⟩
      · rintro (h | h) <;> linarith
      · rw [sub_zero, abs_of_pos h0]; exact h1
    · refine ⟨⟨by linarith, h1⟩, ?_, Or.inr ?_⟩
      · rintro (h | h) <;> linarith
      · rw [abs_of_neg (by linarith)]; linarith

theorem m504_frontier (r : ℝ) (hr : 0 < r) (hr2 : r < 1 / 2) :
    frontier (Ioo (0 : ℝ) r ∪ Ioo (1 - r) 1) = {0, r, 1 - r, 1} := by
  rw [(isOpen_Ioo.union isOpen_Ioo).frontier_eq, closure_union,
    closure_Ioo (by linarith), closure_Ioo (by linarith)]
  ext x
  simp only [mem_sdiff, mem_union, mem_Icc, mem_Ioo, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h | h, hn⟩
    · by_contra hc
      push Not at hc
      exact hn (Or.inl ⟨lt_of_le_of_ne h.1 (Ne.symm hc.1), lt_of_le_of_ne h.2 hc.2.1⟩)
    · by_contra hc
      push Not at hc
      exact hn (Or.inr ⟨lt_of_le_of_ne h.1 (Ne.symm hc.2.2.1), lt_of_le_of_ne h.2 hc.2.2.2⟩)
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨Or.inl ⟨le_rfl, hr.le⟩, ?_⟩
      rintro (h | h) <;> linarith [h.1]
    · refine ⟨Or.inl ⟨hr.le, le_rfl⟩, ?_⟩
      rintro (h | h) <;> linarith [h.1, h.2]
    · refine ⟨Or.inr ⟨le_rfl, by linarith⟩, ?_⟩
      rintro (h | h) <;> linarith [h.1, h.2]
    · refine ⟨Or.inr ⟨by linarith, le_rfl⟩, ?_⟩
      rintro (h | h) <;> linarith [h.1, h.2]

theorem m504_card (r : ℝ) (hr : 0 < r) (hr2 : r < 1 / 2) :
    ({0, r, 1 - r, 1} : Set ℝ).ncard = 4 := by
  rw [ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_pair]
  · linarith
  · simp only [mem_insert_iff, mem_singleton_iff]; rintro (h | h) <;> linarith
  · simp only [mem_insert_iff, mem_singleton_iff]; rintro (h | h | h) <;> linarith

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_504534.main := by
  refine ⟨0, 1, by norm_num, fun h => ?_⟩
  have hv : ((frontier (Set.Ioo (0 : ℝ) 1)).ncard : ℝ) = 2 := by
    rw [frontier_Ioo (by norm_num : (0 : ℝ) < 1), Set.ncard_pair (by norm_num)]
    norm_num
  have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (Set.ncard (frontier {x ∈ Set.Ioo (0 : ℝ) 1 |
          0 < Metric.infDist x (frontier (Set.Ioo (0 : ℝ) 1)) ∧
          Metric.infDist x (frontier (Set.Ioo (0 : ℝ) 1)) < r}) : ℝ) = 4 := by
    have h1 : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), r ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [h1] with r hr
    rw [m504_set r hr.1 hr.2, m504_frontier r hr.1 hr.2, m504_card r hr.1 hr.2]
    norm_num
  have h2 := tendsto_nhds_unique h (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  rw [hv] at h2
  norm_num at h2
