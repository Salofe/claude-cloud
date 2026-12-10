import OMAStatements.S_mo_24723

theorem OMA.solution : type_of% @OMA.S_mo_24723.main := by
  intro N M _ _ act hmul hone hact
  refine ⟨fun p q r => ?_, fun p => ?_, ⟨fun h m => ?_, fun h p => ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · simp only [OMA.S_mo_24723.smul', hact, hmul, mul_assoc]
  · simp only [OMA.S_mo_24723.smul', one_mul, hone]
  · have := congrArg Prod.snd (h (m, 1))
    simpa [OMA.S_mo_24723.smul'] using this
  · simp [OMA.S_mo_24723.smul', h]
  · refine ⟨{ toFun := fun m => { toFun := act m, map_one' := h m, map_mul' := hact m }
              map_one' := ?_, map_mul' := ?_ }, fun m n => rfl⟩
    · ext n
      exact hone n
    · intro m m'
      ext n
      exact hmul m m' n
  · rintro ⟨φ, hφ⟩ m
    rw [← hφ]
    exact map_one (φ m)
