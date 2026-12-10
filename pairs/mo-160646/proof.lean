import OMAStatements.S_mo_160646
import Mathlib

open OMA.S_mo_160646 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160646.main) := by
  rintro ⟨g, hg⟩
  set r : ℝ := Real.sqrt 3 - 2 with hr
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hroot : 1 + 4 * r + r ^ 2 = 0 := by rw [hr]; nlinarith [h3]
  have hzero : liNegThree (r : ℂ) = 0 := by
    unfold liNegThree
    have : (1 + 4 * (r : ℂ) + (r : ℂ) ^ 2) = 0 := by exact_mod_cast hroot
    rw [this, mul_zero, zero_div]
  have hz0 : liNegThree 0 = 0 := by simp [liNegThree]
  have hnorm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have e1 := hg 0 (by simp)
  have e2 := hg (r : ℂ) hnorm
  rw [hz0] at e1
  rw [hzero, e1] at e2
  have : r = 0 := by exact_mod_cast e2.symm
  linarith
