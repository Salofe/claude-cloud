import OMAStatements.S_mo_337578

theorem OMA.solution : type_of% @OMA.S_mo_337578.main := by
  intro hs
  obtain ⟨s, hs⟩ := hs (fun c => Finsupp.single c 1)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset s.support
  have e := congrFun hs c
  have e2 := congrArg (fun f : ℕ →₀ ℚ => f c) e
  simp only [OMA.S_mo_337578.componentComparison, Finsupp.mapRange_apply,
    Finsupp.single_eq_same] at e2
  rw [Finsupp.notMem_support_iff.mp hc] at e2
  simp at e2
