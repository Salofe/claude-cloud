import OMAStatements.S_mo_260730
import Mathlib

/-! Counterexample over the algebraic closure of `ZMod 3`: `f = x₀³ + x₀ x₁³`. In characteristic 3
its partial derivatives are `x₁³, 0, 0`, so `∂₀ f ≠ 0`, but every point `(t, 0, 0)` is critical with
value `t³`. Since the field is infinite and algebraically closed, for any nonzero `g` there is `c`
with `g(c) ≠ 0`, and a cube root `t` of `c` gives a critical point with `g(f(t,0,0)) ≠ 0`. -/

open MvPolynomial

namespace OMA.Helpers

abbrev K260730 := AlgebraicClosure (ZMod 3)

noncomputable def f260730 : MvPolynomial (Fin 3) K260730 := X 0 ^ 3 + X 0 * X 1 ^ 3

instance fact260730 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

theorem d0_260730 : pderiv 0 f260730 = X 1 ^ 3 := by
  simp [f260730, pderiv_X]
  exact CharP.cast_eq_zero _ 3

theorem d1_260730 : pderiv 1 f260730 = 0 := by
  simp [f260730, pderiv_X]
  exact CharP.cast_eq_zero _ 3

theorem d2_260730 : pderiv 2 f260730 = 0 := by
  simp [f260730, pderiv_X]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_260730.main := by
  intro h
  obtain ⟨g, hg, hcrit⟩ := h OMA.Helpers.K260730 OMA.Helpers.f260730
    ⟨0, by rw [OMA.Helpers.d0_260730]; exact pow_ne_zero 3 (X_ne_zero 1)⟩
  obtain ⟨c, hc⟩ : ∃ c, g.eval c ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    exact hg (Polynomial.funext (fun r => by rw [hne r, Polynomial.eval_zero]))
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < 3 by norm_num)
  obtain ⟨i, hi⟩ := hcrit ![t, 0, 0] (by
    simpa [OMA.Helpers.f260730, ht] using hc)
  have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi3 with rfl | rfl | rfl
  · apply hi; rw [OMA.Helpers.d0_260730]; simp
  · apply hi; rw [OMA.Helpers.d1_260730]; simp
  · apply hi; rw [OMA.Helpers.d2_260730]; simp
