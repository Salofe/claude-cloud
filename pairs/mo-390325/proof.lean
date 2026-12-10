import OMAStatements.S_mo_390325

namespace OMA.Helpers

open Polynomial OMA.S_mo_390325

theorem mo390325_expand (l m : Line) :
    onJet l * onJet m = C (l.a * m.a) + C (l.a * m.b + l.b * m.a) * X
      + C (l.a * m.c + l.b * m.b + l.c * m.a) * X ^ 2
      + C (l.b * m.c + l.c * m.b) * X ^ 3 + C (l.c * m.c) * X ^ 4 := by
  simp only [onJet, map_add, map_mul]
  ring

theorem mo390325_coeffs (l m : Line) (h : (X ^ 3 : ℚ[X]) ∣ onJet l * onJet m) :
    l.a * m.a = 0 ∧ l.a * m.b + l.b * m.a = 0 ∧ l.a * m.c + l.b * m.b + l.c * m.a = 0 := by
  rw [Polynomial.X_pow_dvd_iff] at h
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  rw [mo390325_expand] at h0 h1 h2
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨mul_eq_zero.mpr h0, h1, h2⟩

theorem mo390325_part3 :
    ¬ ∃ l m : Line, (X^3 : ℚ[X]) ∣ onJet l * onJet m ∧ atP l * atP m ≠ 0 := by
  rintro ⟨l, m, hd, hne⟩
  obtain ⟨h0, h1, h2⟩ := mo390325_coeffs l m hd
  simp only [atP] at hne
  rcases mul_eq_zero.mp h0 with ha | ha
  · rw [ha] at h1 h2 hne
    simp only [zero_mul, zero_add] at h1 h2
    rcases mul_eq_zero.mp h1 with hb | hb
    · rw [hb] at hne; simp at hne
    · rw [hb] at h2 hne
      simp only [mul_zero, add_zero] at h2
      rcases mul_eq_zero.mp h2 with hb' | hb'
      · rw [hb'] at hne; simp at hne
      · rw [hb'] at hne; simp at hne
  · rw [ha] at h1 h2 hne
    simp only [mul_zero, add_zero] at h1 h2
    rcases mul_eq_zero.mp h1 with hb | hb
    · rw [hb] at h2 hne
      simp only [zero_mul, zero_add] at h2
      rcases mul_eq_zero.mp h2 with hb' | hb'
      · rw [hb'] at hne; simp at hne
      · rw [hb'] at hne; simp at hne
    · rw [hb] at hne; simp at hne

theorem mo390325_part2 (l : Line) (h : l.a ≠ 0 ∨ l.b ≠ 0 ∨ l.c ≠ 0) :
    jetLen l + (if atP l = 0 then 1 else 0) < 2*1+2 := by
  unfold jetLen atP
  by_cases ha : l.a = 0
  · by_cases hb : l.b = 0
    · have hc : l.c ≠ 0 := by
        rcases h with h | h | h
        · exact absurd ha h
        · exact absurd hb h
        · exact h
      simp [ha, hb, hc]
    · simp only [ha, hb, ne_eq, not_true_eq_false, if_false, not_false_eq_true, if_true]
      split_ifs <;> norm_num
  · simp only [ha, ne_eq, not_false_eq_true, if_true]
    split_ifs <;> norm_num

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_390325.main :=
  ⟨by norm_num, OMA.Helpers.mo390325_part2, OMA.Helpers.mo390325_part3⟩
