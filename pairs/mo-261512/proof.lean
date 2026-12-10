import OMAStatements.S_mo_261512
import Mathlib

open MeasureTheory Set OMA.S_mo_261512 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261512.main) := by
  intro h
  obtain ⟨E, hE, hE1, -, g, hg, hae⟩ := h 1 4 one_pos (by norm_num)
  have hs : Real.sqrt (1 * 4) = 2 := by
    rw [show (1 : ℝ) * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs] at hae
  have hfin : IsFiniteMeasure cell := by
    unfold cell
    exact isFiniteMeasure_restrict.mpr (by simp)
  have hcell : cell.real univ = 1 := by
    simp [cell, Measure.real]
  have hg' : g =ᵐ[cell] fun x => (1 / 2 : ℝ) + (3 / 2 : ℝ) * E.indicator (fun _ => (1 : ℝ)) x := by
    filter_upwards [hae] with x hx
    by_cases hxE : x ∈ E
    · simp only [hxE, if_true, one_mul] at hx
      simp [hxE, hx]; norm_num
    · simp only [hxE, if_false] at hx
      simp [hxE]
      linarith
  rw [integral_congr_ae hg', integral_add (integrable_const _)
    ((integrable_const (1 : ℝ)).indicator hE |>.const_mul _), integral_const, integral_const_mul,
    integral_indicator hE] at hg
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hg
  rw [hcell, hE1] at hg
  norm_num at hg
