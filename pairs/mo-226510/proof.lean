import OMAStatements.S_mo_226510
import Mathlib

namespace OMA.Helpers.DoubleGeodesic226510

open Real

theorem dcos2 : deriv (fun t : ℝ => cos (2 * t)) = fun t => (-2) * sin (2 * t) := by
  funext t
  have := ((hasDerivAt_id t).const_mul 2).cos
  simp only [id, mul_one] at this
  rw [this.deriv]; ring

theorem dsin2 : deriv (fun t : ℝ => sin (2 * t)) = fun t => 2 * cos (2 * t) := by
  funext t
  have := ((hasDerivAt_id t).const_mul 2).sin
  simp only [id, mul_one] at this
  rw [this.deriv]; ring

theorem dnsin2 : deriv (fun t : ℝ => (-2) * sin (2 * t)) = fun t => -(4 * cos (2 * t)) := by
  funext t
  have := (((hasDerivAt_id t).const_mul 2).sin.const_mul (-2))
  simp only [id, mul_one] at this
  rw [this.deriv]; ring

theorem dccos2 : deriv (fun t : ℝ => 2 * cos (2 * t)) = fun t => -(4 * sin (2 * t)) := by
  funext t
  have := (((hasDerivAt_id t).const_mul 2).cos.const_mul 2)
  simp only [id, mul_one] at this
  rw [this.deriv]; ring

noncomputable def F : Fin 3 → ℝ → ℝ
  | 0 => fun t => cos (2 * t)
  | 1 => fun t => sin (2 * t)
  | 2 => fun _ => 0

theorem per2 (t : ℝ) : 2 * (t + 2 * π) = 2 * t + ((2 : ℕ) : ℤ) * (2 * π) := by push_cast; ring

end OMA.Helpers.DoubleGeodesic226510

open OMA.Helpers.DoubleGeodesic226510 Real in
theorem OMA.solution : type_of% @OMA.S_mo_226510.main := by
  refine ⟨F, 4, cos, 1/4, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ⟨0, by simp⟩, by norm_num, by norm_num, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨fun t => ?_, ?_⟩
      · show cos (2 * (t + 2 * π)) = cos (2 * t)
        rw [per2]; exact cos_add_int_mul_two_pi _ _
      · exact contDiff_cos.comp (contDiff_const.mul contDiff_id)
    · refine ⟨fun t => ?_, ?_⟩
      · show sin (2 * (t + 2 * π)) = sin (2 * t)
        rw [per2]; exact sin_add_int_mul_two_pi _ _
      · exact contDiff_sin.comp (contDiff_const.mul contDiff_id)
    · exact ⟨fun t => rfl, contDiff_const⟩
  · intro t
    rw [Fin.sum_univ_three]
    show cos (2 * t) ^ 2 + sin (2 * t) ^ 2 + (0:ℝ) ^ 2 = 1
    rw [cos_sq_add_sin_sq]; ring
  · intro t
    rw [Fin.sum_univ_three]
    show (deriv (fun t => cos (2 * t)) t) ^ 2 + (deriv (fun t => sin (2 * t)) t) ^ 2 +
      (deriv (fun _ : ℝ => (0:ℝ)) t) ^ 2 = 4
    rw [dcos2, dsin2, deriv_const]
    nlinarith [sin_sq_add_cos_sq (2 * t)]
  · intro i t
    fin_cases i
    · show deriv (deriv (fun t => cos (2 * t))) t + 4 * cos (2 * t) = 0
      rw [dcos2, dnsin2]; ring
    · show deriv (deriv (fun t => sin (2 * t))) t + 4 * sin (2 * t) = 0
      rw [dsin2, dccos2]; ring
    · show deriv (deriv (fun _ : ℝ => (0:ℝ))) t + 4 * 0 = 0
      simp
  · intro t; exact cos_periodic t
  · exact contDiff_cos
  · intro t
    rw [Real.deriv_cos']
    have h : deriv (fun x : ℝ => -sin x) t = -cos t := by
      have := (Real.hasDerivAt_sin t).neg
      exact this.deriv
    rw [h]; ring
