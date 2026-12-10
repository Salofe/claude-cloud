import OMAStatements.S_mo_160646
import Mathlib

/-! The function vanishes at `0` and at `z = √3 - 2`, a root of `1 + 4z + z²` with `|z| < 1`.
A left inverse would map `0` to both points. -/

open OMA.S_mo_160646

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160646.main) := by
  rintro ⟨g, hg⟩
  set s : ℝ := Real.sqrt 3 with hs
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < s := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3 : s < 2 := by nlinarith
  have hroot : (1 + 4 * ((s - 2 : ℝ) : ℂ) + ((s - 2 : ℝ) : ℂ) ^ 2) = 0 := by
    have : (1 + 4 * (s - 2) + (s - 2) ^ 2 : ℝ) = 0 := by nlinarith
    exact_mod_cast this
  have h0 : liNegThree 0 = 0 := by simp [liNegThree]
  have h1 : liNegThree ((s - 2 : ℝ) : ℂ) = 0 := by
    unfold liNegThree
    rw [hroot, mul_zero, zero_div]
  have hn : ‖((s - 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have a := hg 0 (by simp)
  have b := hg _ hn
  rw [h0] at a
  rw [h1, a] at b
  have : (s - 2 : ℝ) = 0 := by exact_mod_cast b.symm
  linarith
