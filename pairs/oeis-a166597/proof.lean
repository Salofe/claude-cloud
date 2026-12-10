import OMAStatements.S_oeis_a166597

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a166597.main) := by
  rintro ⟨-, -, h⟩
  have hg : OMA.S_oeis_a166597.Gap 2 3 :=
    ⟨Nat.prime_two, Nat.prime_three, by norm_num, fun r h1 h2 => by omega⟩
  have h2 := (h 2 3 (by norm_num) hg).2
  norm_num at h2
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : Real.exp 10 < 31397 := by
    have h1 := Real.exp_one_lt_d9
    have : Real.exp 10 = Real.exp 1 ^ 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc Real.exp 1 ^ 10 < (2.7182818286 : ℝ) ^ 10 := by
          apply pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      _ < 31397 := by norm_num
  have hL : 10 < Real.log 31397 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact he
  have hA : 2 < 1 / Real.log 2 ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hB : 72 / Real.log 31397 ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have : 1 / Real.log 2 ^ 2 ≤ 72 / Real.log 31397 ^ 2 := by
    simpa using h2
  linarith
