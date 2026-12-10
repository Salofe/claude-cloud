import OMAStatements.S_mo_235889

open Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_235889.main := by
  refine ⟨Ioo 0 1 ∪ Ioo 1 2, {0, 1, 2}, fun _ => 1, isOpen_Ioo.union isOpen_Ioo, ?_, ?_,
    inferInstance, (Finset.finite_toSet _).isClosed.closure_eq, contDiff_const, ?_⟩
  · exact (Metric.isBounded_Icc (0 : ℝ) 2).subset
      (union_subset (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num)))
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl)))
  · rw [(isOpen_Ioo.union isOpen_Ioo).frontier_eq, closure_union,
      closure_Ioo (by norm_num), closure_Ioo (by norm_num)]
    ext x
    simp only [mem_sdiff, mem_union, mem_Icc, mem_Ioo, Finset.coe_insert, Finset.coe_singleton,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hx
      push Not at hx
      obtain ⟨hx0, hx1, hx2⟩ := hx
      rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
      · rcases lt_or_gt_of_ne hx1 with h | h
        · exact h2 (Or.inl ⟨lt_of_le_of_ne a (Ne.symm hx0), h⟩)
        · linarith
      · rcases lt_or_gt_of_ne hx1 with h | h
        · linarith
        · exact h2 (Or.inr ⟨h, lt_of_le_of_ne b hx2⟩)
    · rintro (rfl | rfl | rfl)
      · refine ⟨Or.inl ⟨le_rfl, by norm_num⟩, ?_⟩
        rintro (⟨a, _⟩ | ⟨a, _⟩) <;> linarith
      · refine ⟨Or.inl ⟨by norm_num, le_rfl⟩, ?_⟩
        rintro (⟨_, a⟩ | ⟨a, _⟩) <;> linarith
      · refine ⟨Or.inr ⟨by norm_num, le_rfl⟩, ?_⟩
        rintro (⟨_, a⟩ | ⟨_, a⟩) <;> linarith
  · intro ν hν
    have hd : (fun x : ℝ => deriv (fun _ : ℝ => (1 : ℝ)) x) = fun _ => 0 := by
      funext x
      simp
    simp only [hd, integral_zero]
    rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]
    have h0 := hν 0 (by simp)
    have h1 := hν 1 (by simp)
    have h2 := hν 2 (by simp)
    simp only [one_mul]
    rcases abs_eq (zero_le_one) |>.mp h0 with a | a <;>
    rcases abs_eq (zero_le_one) |>.mp h1 with b | b <;>
    rcases abs_eq (zero_le_one) |>.mp h2 with c | c <;>
    · rw [a, b, c]; norm_num
