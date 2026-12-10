import OMAStatements.S_mo_278995

theorem OMA.solution : type_of% @OMA.S_mo_278995.main := by
  intro K _ V _ _ d curv hcurv
  refine ⟨fun k x hx => ?_, fun k x hx => ?_, fun S hS hdd k x hx => ?_⟩
  · rw [LinearMap.mem_ker, hcurv] at hx ⊢
    rw [LinearMap.comp_apply] at hx ⊢
    rw [hx, map_zero]
  · rw [LinearMap.mem_ker, hcurv, LinearMap.comp_apply] at hx
    exact hx
  · rw [LinearMap.mem_ker, hcurv, LinearMap.comp_apply]
    exact hdd k x hx
