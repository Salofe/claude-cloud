import OMAStatements.S_mo_252434

namespace OMA.Helpers

theorem mo252434_comm {A : Type} [Ring A] (a b : A) (h : a * b - b * a = 1) :
    ∀ n : ℕ, a * b ^ (n + 1) - b ^ (n + 1) * a = (n + 1 : ℕ) • b ^ n := by
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have e : a * b ^ (n + 1 + 1) - b ^ (n + 1 + 1) * a =
        (a * b ^ (n + 1) - b ^ (n + 1) * a) * b + b ^ (n + 1) * (a * b - b * a) := by
      simp only [pow_succ, mul_sub, sub_mul, mul_assoc]
      abel
    rw [e, ih, h, mul_one, smul_mul_assoc, ← pow_succ, succ_nsmul _ (n + 1)]

theorem mo252434_ne {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [Nontrivial A] (a b : A)
    (h : a * b - b * a = 1) : ∀ n : ℕ, b ^ n ≠ 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hz
    have e := mo252434_comm a b h n
    rw [hz, mul_zero, zero_mul, sub_zero] at e
    have e2 : ((n + 1 : ℕ) : ℂ) • b ^ n = 0 := by
      rw [Nat.cast_smul_eq_nsmul]; exact e.symm
    rcases smul_eq_zero.mp e2 with h0 | h0
    · exact absurd h0 (by exact_mod_cast Nat.succ_ne_zero n)
    · exact ih h0

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_252434.main := by
  intro A _ _ _ _ a b hab
  have h : a * b - b * a = 1 := sub_eq_zero.mp hab
  have hne := OMA.Helpers.mo252434_ne a b h
  have hbound : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤ 2 * ‖a‖ * ‖b‖ := by
    intro n
    have e := OMA.Helpers.mo252434_comm a b h n
    have hpos : 0 < ‖b ^ n‖ := norm_pos_iff.mpr (hne n)
    have h1 : ‖(n + 1 : ℕ) • b ^ n‖ = ((n + 1 : ℕ) : ℝ) * ‖b ^ n‖ := by
      rw [RCLike.norm_nsmul ℂ, nsmul_eq_mul]
    have h2 : ‖b ^ (n + 1)‖ ≤ ‖b ^ n‖ * ‖b‖ := by
      rw [pow_succ]; exact norm_mul_le _ _
    have h3 : ‖a * b ^ (n + 1) - b ^ (n + 1) * a‖ ≤ 2 * ‖a‖ * (‖b ^ n‖ * ‖b‖) := by
      calc ‖a * b ^ (n + 1) - b ^ (n + 1) * a‖
          ≤ ‖a * b ^ (n + 1)‖ + ‖b ^ (n + 1) * a‖ := norm_sub_le _ _
        _ ≤ ‖a‖ * ‖b ^ (n + 1)‖ + ‖b ^ (n + 1)‖ * ‖a‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ‖a‖ * (‖b ^ n‖ * ‖b‖) + (‖b ^ n‖ * ‖b‖) * ‖a‖ := by
            gcongr
        _ = 2 * ‖a‖ * (‖b ^ n‖ * ‖b‖) := by ring
    rw [e, h1] at h3
    have : ((n + 1 : ℕ) : ℝ) * ‖b ^ n‖ ≤ (2 * ‖a‖ * ‖b‖) * ‖b ^ n‖ := by linarith
    exact le_of_mul_le_mul_right this hpos
  have := hbound (Nat.ceil (2 * ‖a‖ * ‖b‖))
  have hc := Nat.le_ceil (2 * ‖a‖ * ‖b‖)
  push_cast at this
  linarith
