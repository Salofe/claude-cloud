import OMAStatements.S_mo_83728
import Mathlib

/-! The product `J = I₁ I₂ I₃` has absolute norm `N(I₁)N(I₂)N(I₃)`. If `J ≤ R` then `J` is an
integral ideal, whose norm is a natural number, so `±N(J) = 1` forces the sign `+1` and `N(J) = 1`,
hence `J = R`. The converse is immediate from `N(R) = 1`. -/

theorem OMA.solution : type_of% @OMA.S_mo_83728.main := by
  intro R K _ _ _ _ _ _ _ I₁ I₂ I₃ s₁ s₂ s₃
  have hN : FractionalIdeal.absNorm I₁ * FractionalIdeal.absNorm I₂ * FractionalIdeal.absNorm I₃ =
      FractionalIdeal.absNorm (I₁ * I₂ * I₃) := by simp [map_mul]
  have hs : ((s₁ : ℤ) : ℚ) * ((s₂ : ℤ) : ℚ) * ((s₃ : ℤ) : ℚ) = (((s₁ * s₂ * s₃ : ℤˣ) : ℤ) : ℚ) := by
    push_cast; ring
  have hL : (((s₁ : ℤ) : ℚ) * FractionalIdeal.absNorm I₁) *
      (((s₂ : ℤ) : ℚ) * FractionalIdeal.absNorm I₂) *
      (((s₃ : ℤ) : ℚ) * FractionalIdeal.absNorm I₃) =
      (((s₁ * s₂ * s₃ : ℤˣ) : ℤ) : ℚ) * FractionalIdeal.absNorm (I₁ * I₂ * I₃) := by
    rw [← hN, ← hs]; ring
  rw [hL]
  constructor
  · rintro ⟨hle, key⟩
    obtain ⟨I0, hI0⟩ := (FractionalIdeal.le_one_iff_exists_coeIdeal).mp hle
    rw [← hI0, FractionalIdeal.coeIdeal_absNorm] at key
    rcases Int.units_eq_one_or (s₁ * s₂ * s₃) with h | h
    · rw [h] at key
      have key' : Ideal.absNorm I0 = 1 := by
        have : ((Ideal.absNorm I0 : ℕ) : ℚ) = 1 := by simpa using key
        exact_mod_cast this
      rw [Ideal.absNorm_eq_one_iff] at key'
      refine ⟨?_, h⟩
      rw [← hI0, key', FractionalIdeal.coeIdeal_top]
    · rw [h] at key
      have h0 : (0 : ℚ) ≤ ((Ideal.absNorm I0 : ℕ) : ℚ) := Nat.cast_nonneg _
      simp at key
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1.le, ?_⟩
    rw [h1, h2, FractionalIdeal.absNorm_one]
    simp
