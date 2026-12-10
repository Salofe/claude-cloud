import OMAStatements.S_oeis_a162175

theorem OMA.solution : type_of% @OMA.S_oeis_a162175.main := by
  intro n ⟨_, w, hgw, _, _, hw⟩
  set m := OMA.S_oeis_a162175.reducedPrime n
  set g := OMA.S_oeis_a162175.primeGap n
  have hww : w * w ≤ m := by
    calc w * w ≤ (m / w) * w := Nat.mul_le_mul_right w hw
      _ ≤ m := Nat.div_mul_le_self m w
  have hsq : (w : ℝ) ≤ Real.sqrt (m : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have : ((w * w : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hww
    push_cast at this
    nlinarith
  have hg : (g : ℝ) + 1 ≤ w := by exact_mod_cast hgw
  linarith
