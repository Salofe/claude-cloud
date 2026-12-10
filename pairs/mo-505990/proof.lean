import OMAStatements.S_mo_505990

namespace OMA.Helpers

open OMA.S_mo_505990

theorem mo505990_d1 : deriv (fun x : ℝ => 2 + Real.sin x) = Real.cos := by
  funext x
  rw [deriv_const_add, Real.deriv_sin]

theorem mo505990_pos (x : ℝ) : 0 < 2 + Real.sin x := by
  have := Real.neg_one_le_sin x
  linarith

theorem mo505990_prod :
    (fun t => (2 + Real.sin t) * thetaX (fun x : ℝ => 2 + Real.sin x) t) = Real.cos := by
  funext t
  simp only [thetaX, mo505990_d1]
  field_simp [(mo505990_pos t).ne']

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_505990.main) := by
  intro h
  have hc : ContDiff ℝ ⊤ (fun x : ℝ => 2 + Real.sin x) := by fun_prop
  have hp : Function.Periodic (fun x : ℝ => 2 + Real.sin x) (2 * Real.pi) := by
    intro x
    simp only [Real.sin_add_two_pi]
  have := h (fun x => 2 + Real.sin x) hc hp OMA.Helpers.mo505990_pos (Real.pi / 2)
  simp only [OMA.S_mo_505990.ddCtop, OMA.S_mo_505990.codiffLee, OMA.S_mo_505990.thetaX,
    OMA.Helpers.mo505990_d1, Real.deriv_cos,
    Real.sin_pi_div_two, Real.cos_pi_div_two] at this
  norm_num at this
