import OMAStatements.S_mo_115039

theorem OMA.solution : type_of% @OMA.S_mo_115039.main := by
  rintro m hm ⟨u, hu⟩
  have hm0 : m ≠ 0 := by omega
  have e0 := congrArg (fun f => PowerSeries.coeff 0 f) hu
  have e1 := congrArg (fun f => PowerSeries.coeff m f) hu
  have e2 := congrArg (fun f => PowerSeries.coeff (m + 1) f) hu
  simp only [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_expand, map_add,
    PowerSeries.coeff_one] at e0 e1 e2
  have d1 : ¬ m ∣ m + 1 := by
    intro hd
    have := (Nat.dvd_add_right (dvd_refl m)).mp hd
    have := Nat.le_of_dvd one_pos this
    omega
  simp only [dvd_zero, if_true, Nat.zero_div, dvd_refl, Nat.div_self (Nat.pos_of_ne_zero hm0),
    le_refl, Nat.sub_self, d1, if_false, Nat.le_succ, Nat.add_sub_cancel_left] at e0 e1 e2
  have hz : ¬ m ≤ 0 := by omega
  simp only [hz, if_false] at e0
  simp at e1 e2
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at e0
  rw [e0, ← e2] at e1
  norm_num at e1
