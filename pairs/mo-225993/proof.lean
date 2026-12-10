import OMAStatements.S_mo_225993

namespace OMA.Helpers

theorem copp225993_bound (n : ℕ) (hn : 1 < n) (X : ℤ) (hX : (X : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4 - 0.05))
    (B : ℤ) (hB : Real.sqrt n ≤ (B : ℝ)) :
    (X : ℝ) < Real.exp (Real.log (B : ℝ) ^ 2 / ((1 : ℝ) * Real.log (n : ℝ))) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn'
  have hsqrtpos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hlogB : Real.log (n : ℝ) / 2 ≤ Real.log (B : ℝ) := by
    have h1 : Real.log (Real.sqrt n) ≤ Real.log (B : ℝ) := Real.log_le_log hsqrtpos hB
    rw [Real.log_sqrt (by linarith)] at h1
    exact h1
  have hq : Real.log (n : ℝ) / 4 ≤ Real.log (B : ℝ) ^ 2 / ((1 : ℝ) * Real.log (n : ℝ)) := by
    rw [one_mul, le_div_iff₀ hlogn]
    have h0 : 0 ≤ Real.log (n : ℝ) / 2 := by positivity
    nlinarith [mul_le_mul hlogB hlogB h0 (h0.trans hlogB)]
  have hpow : (n : ℝ) ^ ((1 : ℝ) / 4 - 0.05) < Real.exp (Real.log (n : ℝ) / 4) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_lt_exp.2
    nlinarith
  calc (X : ℝ) ≤ _ := hX
    _ < _ := hpow
    _ ≤ _ := Real.exp_le_exp.2 hq

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_225993.main := by
  intro k a b n hn ha hab hb
  intro P B X
  have hm1 : 2 ≤ 2 ^ k * b + 1 := by omega
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; omega
    · exact h
  have hn1 : 1 < n := by
    rw [hn]; nlinarith
  have hsq : n < (2 ^ k * b + 1) * (2 ^ k * b + 1) := by
    rw [hn]; exact Nat.mul_lt_mul_of_pos_right hab (by omega)
  have hdeg : P.natDegree = 1 := by
    show (Polynomial.C ((2 : ℤ)^k) * Polynomial.X + Polynomial.C 1).natDegree = 1
    exact Polynomial.natDegree_linear (by positivity)
  have hBge : Real.sqrt n ≤ (B : ℝ) := Int.le_ceil _
  have hXle : (X : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4 - 0.05) := Int.floor_le _
  refine ⟨hdeg, ?_, (b : ℤ), rfl, ?_, ?_⟩
  · rw [hdeg]; push_cast
    exact OMA.Helpers.copp225993_bound n hn1 X hXle B hBge
  · rw [abs_of_nonneg (by positivity)]
    exact Int.le_floor.2 (by exact_mod_cast hb.le)
  · intro d
    have heval : P.eval (b : ℤ) = ((2 ^ k * b + 1 : ℕ) : ℤ) := by
      simp [P]
    have hdvd : (2 ^ k * b + 1) ∣ n := ⟨a, by rw [hn, Nat.mul_comm]⟩
    have hd : d = 2 ^ k * b + 1 := by
      show Int.gcd (n : ℤ) (P.eval (b : ℤ)) = _
      rw [heval, Int.gcd_natCast_natCast, Nat.gcd_eq_right hdvd]
    rw [hd]
    refine ⟨?_, by omega, ?_, hdvd⟩
    · apply Int.ceil_le.2
      rw [Real.sqrt_le_left]
      · push_cast
        have : ((n : ℕ) : ℝ) < ((2 ^ k * b + 1 : ℕ) : ℝ) * ((2 ^ k * b + 1 : ℕ) : ℝ) := by
          exact_mod_cast hsq
        push_cast at this
        nlinarith
      · positivity
    · rw [hn]
      have : 1 * (2 ^ k * b + 1) < a * (2 ^ k * b + 1) := Nat.mul_lt_mul_of_pos_right ha (by omega)
      omega
