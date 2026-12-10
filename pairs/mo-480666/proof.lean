import OMAStatements.S_mo_480666

theorem OMA.solution : type_of% @OMA.S_mo_480666.main := by
  refine ⟨fun {E V} _ _ v e => ?_, fun {ι} _ tail head => ?_⟩
  · have hd : (∀ F : V →ₗ[ℝ] ℝ, F (v e) = 0) ↔ v e = 0 :=
      Module.forall_dual_apply_eq_zero_iff ℝ (v e)
    rw [hd]
    constructor
    · constructor
      · rintro ⟨c, hc, h⟩
        exact (smul_eq_zero.mp h).resolve_left hc.ne'
      · intro h
        exact ⟨1, one_pos, by rw [h, smul_zero]⟩
    · constructor
      · rintro ⟨c, hc, h⟩
        exact (smul_eq_zero.mp h).resolve_left hc.ne
      · intro h
        exact ⟨-1, by norm_num, by rw [h, smul_zero]⟩
  · constructor
    · intro h
      by_contra hne
      have := congrFun h head
      simp [OMA.S_mo_480666.incidence, Ne.symm hne] at this
    · rintro rfl
      funext j
      simp [OMA.S_mo_480666.incidence]
