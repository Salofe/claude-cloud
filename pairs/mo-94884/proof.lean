import OMAStatements.S_mo_94884

theorem OMA.solution : type_of% @OMA.S_mo_94884.main := by
  intro U x z f hU hf
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let φ : ContDiffBump x := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  refine ⟨fun y => f y + (φ y) • (z - f x), ?_, ?_, ?_⟩
  · exact hf.add (φ.contDiff.smul contDiff_const)
  · intro y hy
    have hyb : y ∉ Metric.ball x ε := fun h => hball h hy
    have hd : ε ≤ dist y x := by
      rw [Metric.mem_ball, not_lt] at hyb
      exact hyb
    have h0 : φ y = 0 := φ.zero_of_le_dist hd
    simp [h0]
  · have h1 : φ x = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by
      show (0 : ℝ) ≤ ε / 2
      linarith))
    simp [h1]
