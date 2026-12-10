import OMAStatements.S_mo_283398

namespace OMA.Helpers

open OMA.S_mo_283398

theorem m283_key (r : Fin 3 → R) (F : Q) :
    Polynomial.expand R 2 (pivot r F) =
      MvPolynomial.aeval (fun k => Polynomial.X * Polynomial.C (r k)) (cone F) := by
  have h : ((Polynomial.expand R 2).restrictScalars ℂ).comp (pivot r) =
      (MvPolynomial.aeval (fun k => Polynomial.X * Polynomial.C (r k)) :
        A →ₐ[ℂ] Polynomial R).comp cone := by
    apply MvPolynomial.algHom_ext
    intro p
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, pivot, cone,
      MvPolynomial.aeval_X, map_mul, Polynomial.expand_X, Polynomial.expand_C]
    ring
  exact congrArg (fun φ => φ F) h

theorem m283_pivot (r : Fin 3 → R) (F : Q) (hF : cone F = MvPolynomial.X 2 ^ 2) :
    pivot r F = Polynomial.X * Polynomial.C (r 2 ^ 2) := by
  apply Polynomial.expand_injective (R := R) (by norm_num : 0 < 2)
  rw [m283_key, hF, map_pow, MvPolynomial.aeval_X, map_mul, Polynomial.expand_X,
    Polynomial.expand_C, Polynomial.C_pow]
  ring

end OMA.Helpers

open OMA.S_mo_283398 in
theorem OMA.solution : type_of% @OMA.S_mo_283398.main := by
  intro F hF
  have he : exceptionalChart F = Polynomial.X := by
    unfold exceptionalChart
    rw [OMA.Helpers.m283_pivot _ F hF]
    simp
  have hd : divisorChart F = Polynomial.C (MvPolynomial.X 0 : R) * Polynomial.X ^ 2 := by
    unfold divisorChart
    rw [OMA.Helpers.m283_pivot _ F hF]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
    simp [MvPolynomial.aeval_X]
  have h1 : (exceptionalChart F).natTrailingDegree = 1 := by
    rw [he, Polynomial.natTrailingDegree_X]
  have h2 : (divisorChart F).natTrailingDegree = 2 := by
    rw [hd, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.natTrailingDegree_monomial (MvPolynomial.X_ne_zero 0)]
  refine ⟨h2, h1, ?_⟩
  rw [h1, h2]
  norm_num
