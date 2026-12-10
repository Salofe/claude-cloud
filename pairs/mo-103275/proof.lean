import OMAStatements.S_mo_103275

theorem OMA.solution : type_of% @OMA.S_mo_103275.main := by
  intro w hw
  refine ⟨?_, fun t ht => ?_⟩
  · simp [OMA.S_mo_103275.solution]
  · unfold OMA.S_mo_103275.solution
    apply mul_pos (Real.exp_pos _)
    apply intervalIntegral.intervalIntegral_pos_of_pos_on _ (fun s _ => Real.exp_pos _) ht
    apply Continuous.intervalIntegrable
    fun_prop
