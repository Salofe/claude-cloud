import OMAStatements.S_mo_76443

theorem OMA.solution : type_of% @OMA.S_mo_76443.main := by
  intro A _ M _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro I J K
    constructor
    · intro h r hr
      rw [Submodule.mem_colon]
      intro s hs
      exact h (Ideal.mul_mem_mul hr hs)
    · intro h
      rw [Ideal.mul_le]
      intro r hr s hs
      have := Submodule.mem_colon.mp (h hr) s hs
      simpa [smul_eq_mul] using this
  · intro I U V
    constructor
    · intro h r hr
      rw [Submodule.mem_colon]
      intro s hs
      exact h (Submodule.smul_mem_smul hr hs)
    · intro h
      rw [Submodule.smul_le]
      intro r hr u hu
      exact Submodule.mem_colon.mp (h hr) u hu
  · intro U r _
    rw [Submodule.mem_colon]
    intro s hs
    exact U.smul_mem r hs
  · intro U V W
    rw [Ideal.mul_le]
    intro r hr s hs
    rw [Submodule.mem_colon]
    intro u hu
    rw [mul_smul]
    exact Submodule.mem_colon.mp hr _ (Submodule.mem_colon.mp hs u hu)
  · intro U V
    exact (Submodule.annihilator_map_mkQ_eq_colon).symm
