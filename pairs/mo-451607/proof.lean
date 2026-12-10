import OMAStatements.S_mo_451607

theorem OMA.solution : type_of% @OMA.S_mo_451607.main := by
  refine ⟨fun y => 2 * Real.sqrt (min |y| 1), ?_, ?_, fun _ => 0, fun t => t ^ 2, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro y
    refine ⟨by positivity, ?_⟩
    have h1 : Real.sqrt (min |y| 1) ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact min_le_right _ _
    linarith
  · simp
  · simp
  · intro t _
    simpa using hasDerivAt_const t (0 : ℝ)
  · intro t ht
    obtain ⟨h0, h1⟩ := ht
    have hmin : min |t ^ 2| 1 = t ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg t)]
      exact min_eq_left (by nlinarith)
    have hb : 2 * Real.sqrt (min |t ^ 2| 1) = 2 * t := by
      rw [hmin, Real.sqrt_sq h0]
    show HasDerivAt (fun t => t ^ 2) (2 * Real.sqrt (min |t ^ 2| 1)) t
    rw [hb]
    simpa using hasDerivAt_pow 2 t
