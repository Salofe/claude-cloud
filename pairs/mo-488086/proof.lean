import OMAStatements.S_mo_488086
import Mathlib

/-! Direct computation: the `n`-th coefficient of `U_m` of the bracket is `m⁻¹ Σ_v ζ^{vn}` times the
`n`-th coefficient of the bracket, and the latter expands by `coeff_mul`. -/

open OMA.S_mo_488086 in
theorem OMA.solution : type_of% @OMA.S_mo_488086.main := by
  intro k l r m _ _ _ f g n
  simp only [OMA.S_mo_488086.U, OMA.S_mo_488086.bracket, OMA.S_mo_488086.translate, OMA.S_mo_488086.Dpow, map_smul, map_sum, PowerSeries.coeff_mk,
    PowerSeries.coeff_mul, smul_eq_mul]
  simp only [mul_assoc, Finset.sum_mul]
