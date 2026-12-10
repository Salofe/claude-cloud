import OMAStatements.S_mo_461229

namespace OMA.Helpers

open MeasureTheory

theorem mo461229_int (k : ℝ) (hk : 0 < k) (s t : ℝ) :
    (∫ r in Set.Iic s, Real.exp (-(k^2)*(t-r)) * Real.exp (-(k^2)*(s-r))) =
      Real.exp (-(k^2)*(t-s)) / (2*k^2) := by
  have hf : (fun r => Real.exp (-(k^2)*(t-r)) * Real.exp (-(k^2)*(s-r))) =
      fun r => Real.exp (-(k^2)*(t+s)) * Real.exp ((2*k^2) * r) := by
    funext r
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [hf, integral_const_mul, integral_exp_mul_Iic (by positivity), mul_div_assoc', ← Real.exp_add]
  ring_nf

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_461229.main := by
  intro k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    exact (((hasDerivAt_id' t).const_mul (-(k^2))).exp).congr_deriv (by ring)
  · intro x
    refine ⟨(((hasDerivAt_id' x).const_mul k).cos).congr_deriv (by ring), ?_⟩
    exact ((((hasDerivAt_id' x).const_mul k).sin).const_mul (-k)).congr_deriv (by ring)
  · intro s t _
    exact OMA.Helpers.mo461229_int k hk s t
  · rw [OMA.Helpers.mo461229_int k hk 0 (1 / k^2)]
    congr 2
    field_simp
    ring
