import OMAStatements.S_mo_424795

/-!
Proof for MO 424795 (2 x 2 Hermitian eigenvalues). With
`s = sqrt ((a - d)^2 + 4 (b^2 + c^2))` take `l1 = (a + d - s)/2` and `l2 = (a + d + s)/2`.
The characteristic polynomial is `z^2 - (a + d) z + a d - (b^2 + c^2)` and
`l1 * l2 = ((a + d)^2 - s^2)/4 = a d - (b^2 + c^2)`; the gap is `s`, which vanishes exactly
when `a = d` and `b = c = 0`.
-/

namespace OMA.Helpers

open OMA.S_mo_424795

theorem mo424795_disc_nonneg (a b c d : ℝ) : 0 ≤ (a - d) ^ 2 + 4 * (b ^ 2 + c ^ 2) := by
  positivity

theorem mo424795_main (a b c d : ℝ) :
    ∃ l₁ l₂ : ℝ,
      l₁ ≤ l₂ ∧
      (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - herm2 a b c d).det =
        (z - (l₁ : ℂ)) * (z - (l₂ : ℂ))) ∧
      (l₂ - l₁) ^ 2 = (a - d) ^ 2 + 4 * (b ^ 2 + c ^ 2) ∧
      (l₁ = l₂ ↔ a = d ∧ b = 0 ∧ c = 0) := by
  set D := (a - d) ^ 2 + 4 * (b ^ 2 + c ^ 2) with hD
  have hD0 : 0 ≤ D := mo424795_disc_nonneg a b c d
  set s := Real.sqrt D with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg D
  have hss : s ^ 2 = D := Real.sq_sqrt hD0
  refine ⟨(a + d - s) / 2, (a + d + s) / 2, by linarith, fun z => ?_, by nlinarith, ?_⟩
  · have hss' : ((s : ℝ) : ℂ) ^ 2 = ((a - d) ^ 2 + 4 * (b ^ 2 + c ^ 2) : ℝ) := by
      rw [← hD, ← hss]; push_cast; ring
    simp only [herm2, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, smul_eq_mul, mul_one, mul_zero]
    push_cast at hss' ⊢
    linear_combination (1 / 4 : ℂ) * hss' + (c : ℂ) ^ 2 * Complex.I_sq
  · constructor
    · intro h
      have h0 : s = 0 := by linarith
      have hD' : D = 0 := by rw [← hss, h0]; ring
      have h1 : (a - d) ^ 2 = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg b, sq_nonneg c]
      have h2 : b ^ 2 = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg b, sq_nonneg c]
      have h3 : c ^ 2 = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg b, sq_nonneg c]
      refine ⟨by nlinarith [pow_eq_zero_iff (n := 2) (a := a - d) two_ne_zero |>.1 h1],
        pow_eq_zero_iff two_ne_zero |>.1 h2, pow_eq_zero_iff two_ne_zero |>.1 h3⟩
    · rintro ⟨rfl, rfl, rfl⟩
      have : D = 0 := by rw [hD]; ring
      have : s = 0 := by rw [hs, this, Real.sqrt_zero]
      rw [this]
      ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_424795.main := OMA.Helpers.mo424795_main
