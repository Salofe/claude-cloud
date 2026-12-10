import OMAStatements.S_mo_498046

theorem OMA.solution : type_of% @OMA.S_mo_498046.main := by
  intro t r s hr hs
  set K := IntermediateField.adjoin ℚ ({r} : Set ℂ)
  have hrK : r ∈ K := IntermediateField.mem_adjoin_simple_self ℚ r
  have hr0 : r ≠ 0 := by
    rintro rfl
    norm_num at hr
  have hr1 : 1 + r ≠ 0 := by
    intro h
    have : r = -1 := by linear_combination h
    rw [this] at hr
    ring_nf at hr
    norm_num at hr
  have key : (s - r) * ((1 + r) * s + 1) * (r * s + 1 + r) = 0 := by
    linear_combination (r * (1 + r)) * hs - (s * (s + 1)) * hr
  rcases mul_eq_zero.mp key with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rw [sub_eq_zero.mp h]
      exact hrK
    · have : s = -1 / (1 + r) := by
        field_simp
        linear_combination h
      rw [this]
      exact div_mem (neg_mem (one_mem K)) (add_mem (one_mem K) hrK)
  · have : s = -(1 + r) / r := by
      field_simp
      linear_combination h
    rw [this]
    exact div_mem (neg_mem (add_mem (one_mem K) hrK)) hrK
