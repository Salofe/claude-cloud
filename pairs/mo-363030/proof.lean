import OMAStatements.S_mo_363030

open OMA.S_mo_363030 in
theorem OMA.solution : type_of% @OMA.S_mo_363030.main := by
  intro n m x _ hx0 hx1
  have hc : ∀ q j, 0 ≤ c n q j := fun q j => by unfold c; positivity
  have hN : 0 ≤ normFactor n m.natAbs := Real.sqrt_nonneg _
  have hS : 0 ≤ Real.sqrt ((1 - x ^ 2) ^ m.natAbs) := Real.sqrt_nonneg _
  have hsign : |(if m < 0 then (1 : ℝ) else (-1 : ℝ) ^ m.natAbs)| = 1 := by
    split_ifs <;> simp
  unfold L
  simp only
  rw [abs_mul, abs_mul, hsign, one_mul, abs_of_nonneg (mul_nonneg hN hS)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hN hS)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hc _ _)]
  calc c n m.natAbs j * |x ^ (n - m.natAbs - 2 * j)| ≤ c n m.natAbs j * 1 := by
        apply mul_le_mul_of_nonneg_left _ (hc _ _)
        rw [abs_pow, abs_of_nonneg hx0]
        exact pow_le_one₀ hx0 hx1
    _ = c n m.natAbs j := mul_one _
