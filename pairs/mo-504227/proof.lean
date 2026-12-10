import OMAStatements.S_mo_504227
import Mathlib

/-! The autonomous density `L(y, v) = e^(y+v)` has `L_vy = L_vv = L_y = e^(y+v)`, so its Euler
expression is `e^(y+v) (a + v - 1)` with the nowhere-zero factor `m = e^(y+v)`. The hypothesis
therefore holds, but no 1-periodic function has derivative identically `1`, since such a function
would increase by `1` over a period. -/

open OMA.S_mo_504227

namespace OMA.Helpers

theorem dexp_right504227 (c : ℝ) : deriv (fun w => Real.exp (c + w)) = fun w => Real.exp (c + w) := by
  funext w
  have := ((hasDerivAt_id w).const_add c).exp
  simpa using this.deriv

theorem dexp_left504227 (c : ℝ) : deriv (fun z => Real.exp (z + c)) = fun z => Real.exp (z + c) := by
  funext z
  have := ((hasDerivAt_id z).add_const c).exp
  simpa using this.deriv

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504227.main) := by
  intro h
  obtain ⟨φ, hper, hd⟩ := h ⟨fun y v => Real.exp (y + v), by
    show ContDiff ℝ ⊤ (fun p : ℝ × ℝ => Real.exp (p.1 + p.2))
    exact Real.contDiff_exp.comp (contDiff_fst.add contDiff_snd),
    fun y v => Real.exp (y + v), fun y v a => ⟨(Real.exp_pos _).ne', by
      unfold EL
      simp only [OMA.Helpers.dexp_right504227, OMA.Helpers.dexp_left504227]
      ring⟩⟩
  have hc : ∀ x, φ x - x = φ 0 - 0 := by
    intro x
    have hd0 : ∀ x, HasDerivAt (fun x => φ x - x) 0 x := by
      intro x
      have := (hd x).sub (hasDerivAt_id' x)
      rwa [sub_self] at this
    exact is_const_of_deriv_eq_zero
      (fun x => (hd0 x).differentiableAt) (fun x => (hd0 x).deriv) x 0
  have h1 := hc 1
  have h2 := hper 0
  rw [zero_add] at h2
  rw [h2] at h1
  linarith
