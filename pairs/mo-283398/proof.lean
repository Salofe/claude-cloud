import OMAStatements.S_mo_283398

namespace OMA.Helpers
open OMA.S_mo_283398 Polynomial

noncomputable def blowup283398Theta (r : Fin 3 → R) : A →ₐ[ℂ] R[X] :=
  MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (r i))

theorem blowup283398_factor (r : Fin 3 → R) :
    (blowup283398Theta r).comp cone = ((Polynomial.expand R 2).restrictScalars ℂ).comp (pivot r) := by
  apply MvPolynomial.algHom_ext
  intro p
  simp only [AlgHom.comp_apply, cone, pivot, blowup283398Theta, MvPolynomial.aeval_X, map_mul,
    AlgHom.restrictScalars_apply, Polynomial.expand_X, Polynomial.expand_C]
  ring

theorem blowup283398_pivot (r : Fin 3 → R) (F : Q) (hF : cone F = MvPolynomial.X 2 ^ 2) :
    pivot r F = Polynomial.X * Polynomial.C (r 2 ^ 2) := by
  apply Polynomial.expand_injective (show 0 < 2 by norm_num)
  have h := congrArg (fun φ => φ F) (blowup283398_factor r)
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h
  rw [← h, hF]
  simp [blowup283398Theta, Polynomial.expand_X, Polynomial.expand_C, mul_pow]
  try ring

end OMA.Helpers

open OMA.S_mo_283398 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_283398.main := by
  intro F hF
  have hE : exceptionalChart F = Polynomial.X := by
    rw [exceptionalChart, OMA.Helpers.blowup283398_pivot _ F hF]
    simp
  have hD : divisorChart F = Polynomial.C (MvPolynomial.X 0 : R) * Polynomial.X ^ 2 := by
    rw [divisorChart, OMA.Helpers.blowup283398_pivot _ F hF]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
    simp
    try ring
  have h0 : (MvPolynomial.X 0 : R) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hDt : (divisorChart F).natTrailingDegree = 2 := by
    rw [hD, Polynomial.natTrailingDegree_mul_X_pow (Polynomial.C_ne_zero.mpr h0)]
    simp
  have hEt : (exceptionalChart F).natTrailingDegree = 1 := by
    rw [hE, Polynomial.natTrailingDegree_X]
  refine ⟨hDt, hEt, ?_⟩
  rw [hDt, hEt]
  norm_num
