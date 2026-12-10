import OMAStatements.S_mo_412501

open Polynomial OMA.S_mo_412501 in
theorem OMA.solution : type_of% @OMA.S_mo_412501.main := by
  refine ⟨fun v => ⟨(C v.1, C v.2), by simp [evaluate]⟩, fun a b s => ?_, ?_⟩
  · simp [evaluate, sectionAction, fiberAction]
  · rintro ⟨f, hinv, heq⟩
    have hv := heq 1 0 (0, 1)
    have hfix : fiberAction 1 0 ((0 : ℂ), (1 : ℂ)) = (0, 1) := by simp [fiberAction]
    rw [hfix] at hv
    have h1 := congrArg Prod.fst hv
    simp only [sectionAction, map_zero, zero_add, one_mul, map_one] at h1
    have hX : (X : ℂ[X]) * (f (0, 1)).2 = 0 := by
      have := congrArg (fun p => p - (f (0, 1)).1) h1
      simp only [sub_self, add_sub_cancel_left] at this
      exact this.symm
    have h2 : (f (0, 1)).2 = 0 := by
      rcases mul_eq_zero.mp hX with h | h
      · exact absurd h X_ne_zero
      · exact h
    have h3 := congrArg Prod.snd (hinv (0, 1))
    simp only [evaluate, h2, eval_zero] at h3
    exact zero_ne_one h3
