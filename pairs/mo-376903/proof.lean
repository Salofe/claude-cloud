import OMAStatements.S_mo_376903

theorem OMA.solution : type_of% @OMA.S_mo_376903.main := by
  refine ⟨Real.exp, Real.contDiff_exp, fun x => by rw [Real.deriv_exp]; exact (Real.exp_pos x).ne',
    fun ⟨x, hx⟩ => (Real.exp_pos x).ne' hx, ?_⟩
  intro ε hε
  refine ⟨fun x => Real.exp x - ε / 2, Real.contDiff_exp.sub contDiff_const, ?_,
    ⟨ε / 2, by linarith, by linarith, ?_⟩, ⟨Real.log (ε / 2), ?_⟩, ?_⟩
  · intro x
    rw [deriv_sub_const, Real.deriv_exp]
    exact (Real.exp_pos x).ne'
  · intro x
    rw [Real.dist_eq, sub_sub_cancel, abs_of_pos (by linarith)]
  · simp only
    rw [Real.exp_log (by linarith), sub_self]
  · rintro ⟨e⟩
    have hx : Real.exp (Real.log (ε / 2)) - ε / 2 = 0 := by
      rw [Real.exp_log (by linarith), sub_self]
    obtain ⟨y, hy⟩ := e.symm ⟨Real.log (ε / 2), hx⟩
    exact (Real.exp_pos y).ne' hy
