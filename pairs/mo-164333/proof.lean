import OMAStatements.S_mo_164333

theorem OMA.solution : type_of% @OMA.S_mo_164333.main := by
  intro f hf h3 x
  have hlin : ∀ y : ℤ_[2], f y = y * f 1 := by
    have heq : (fun y : ℤ_[2] => f y) = (fun y => y * f 1) := by
      apply PadicInt.denseRange_intCast.equalizer hf (continuous_id.mul continuous_const)
      funext n
      simp only [Function.comp_apply]
      have : ((n : ℤ) : ℤ_[2]) = n • (1 : ℤ_[2]) := by simp
      rw [this, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
      simp
    intro y
    exact congrFun heq y
  set a := f 1 with ha
  have hcube : a ^ 3 = 1 := by
    have := h3 1
    rw [hlin (f (f 1)), hlin (f 1), ← ha] at this
    calc a ^ 3 = a * a * a := by ring
      _ = 1 := by rw [← this]
  have hfac : (a - 1) * (a ^ 2 + a + 1) = 0 := by
    have : (a - 1) * (a ^ 2 + a + 1) = a ^ 3 - 1 := by ring
    rw [this, hcube, sub_self]
  have hne : a ^ 2 + a + 1 ≠ 0 := by
    intro h
    have h2 := congrArg (PadicInt.toZMod (p := 2)) h
    simp only [map_add, map_pow, map_one, map_zero] at h2
    generalize PadicInt.toZMod a = b at h2
    revert h2
    revert b
    decide
  have ha1 : a = 1 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hne
  rw [hlin x, ha1, mul_one]
