import OMAStatements.S_mo_83728
import Mathlib

open scoped nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_mo_83728.main := by
  intro R K _ _ _ _ _ _ _ I₁ I₂ I₃ s₁ s₂ s₃
  have hsplit : (((s₁ : ℤ) : ℚ) * FractionalIdeal.absNorm I₁) *
      (((s₂ : ℤ) : ℚ) * FractionalIdeal.absNorm I₂) *
      (((s₃ : ℤ) : ℚ) * FractionalIdeal.absNorm I₃) =
      (((s₁ * s₂ * s₃ : ℤˣ) : ℤ) : ℚ) * FractionalIdeal.absNorm (I₁ * I₂ * I₃) := by
    rw [map_mul, map_mul]
    push_cast
    ring
  rw [hsplit]
  set σ := s₁ * s₂ * s₃
  set J := I₁ * I₂ * I₃
  have hN := FractionalIdeal.absNorm_nonneg J
  constructor
  · rintro ⟨hle, hn⟩
    obtain ⟨J₀, hJ₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
    rcases Int.units_eq_one_or σ with hσ | hσ
    · rw [hσ] at hn
      simp only [Units.val_one, Int.cast_one, one_mul] at hn
      rw [← hJ₀, FractionalIdeal.coeIdeal_absNorm] at hn
      have h1 : Ideal.absNorm J₀ = 1 := by exact_mod_cast hn
      rw [Ideal.absNorm_eq_one_iff] at h1
      refine ⟨?_, hσ⟩
      rw [← hJ₀, h1, FractionalIdeal.coeIdeal_top]
    · rw [hσ] at hn
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hn
      linarith
  · rintro ⟨hJ, hσ⟩
    refine ⟨le_of_eq hJ, ?_⟩
    rw [hJ, hσ, FractionalIdeal.absNorm_one]
    simp
