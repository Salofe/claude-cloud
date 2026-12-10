import OMAStatements.S_mo_307106
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_307106

theorem mo307106_swap1 (U : Matrix (Fin 3) (Fin 3) ℂ) (i j k l : Fin 3) :
    J U j i k l = -J U i j k l := by
  unfold J
  have e : U j k * U i l * (starRingEnd ℂ) (U j l) * (starRingEnd ℂ) (U i k) =
      (starRingEnd ℂ) (U i k * U j l * (starRingEnd ℂ) (U i l) * (starRingEnd ℂ) (U j k)) := by
    simp only [map_mul, Complex.conj_conj]
    ring
  rw [e, Complex.conj_im]

theorem mo307106_swap2 (U : Matrix (Fin 3) (Fin 3) ℂ) (i j k l : Fin 3) :
    J U i j l k = -J U i j k l := by
  unfold J
  have e : U i l * U j k * (starRingEnd ℂ) (U i k) * (starRingEnd ℂ) (U j l) =
      (starRingEnd ℂ) (U i k * U j l * (starRingEnd ℂ) (U i l) * (starRingEnd ℂ) (U j k)) := by
    simp only [map_mul, Complex.conj_conj]
    ring
  rw [e, Complex.conj_im]

theorem mo307106_row (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (i j k : Fin 3) (hij : i ≠ j) : J U i j k 0 + J U i j k 1 + J U i j k 2 = 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) j) i
  rw [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hij), Fin.sum_univ_three] at h
  simp only [Matrix.star_apply, RCLike.star_def] at h
  unfold J
  rw [← Complex.add_im, ← Complex.add_im]
  have e : U i k * U j 0 * (starRingEnd ℂ) (U i 0) * (starRingEnd ℂ) (U j k) +
      U i k * U j 1 * (starRingEnd ℂ) (U i 1) * (starRingEnd ℂ) (U j k) +
      U i k * U j 2 * (starRingEnd ℂ) (U i 2) * (starRingEnd ℂ) (U j k) =
      U i k * (starRingEnd ℂ) (U j k) * (U j 0 * (starRingEnd ℂ) (U i 0) +
        U j 1 * (starRingEnd ℂ) (U i 1) + U j 2 * (starRingEnd ℂ) (U i 2)) := by ring
  rw [e, h, mul_zero, Complex.zero_im]

theorem mo307106_col (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (j k l : Fin 3) (hkl : k ≠ l) : J U 0 j k l + J U 1 j k l + J U 2 j k l = 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) l) k
  rw [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hkl), Fin.sum_univ_three] at h
  simp only [Matrix.star_apply, RCLike.star_def] at h
  unfold J
  rw [← Complex.add_im, ← Complex.add_im]
  have e : U 0 k * U j l * (starRingEnd ℂ) (U 0 l) * (starRingEnd ℂ) (U j k) +
      U 1 k * U j l * (starRingEnd ℂ) (U 1 l) * (starRingEnd ℂ) (U j k) +
      U 2 k * U j l * (starRingEnd ℂ) (U 2 l) * (starRingEnd ℂ) (U j k) =
      U j l * (starRingEnd ℂ) (U j k) * ((starRingEnd ℂ) (U 0 l) * U 0 k +
        (starRingEnd ℂ) (U 1 l) * U 1 k + (starRingEnd ℂ) (U 2 l) * U 2 k) := by ring
  rw [e, h, mul_zero, Complex.zero_im]

theorem mo307106_v0101 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 0 1 0 1 = J U 0 1 0 1 := by
  linear_combination 0

theorem mo307106_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

theorem mo307106_v0102 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 0 1 0 2 = -J U 0 1 0 1 := by
  linear_combination (1 : ℝ) * (mo307106_row U hU 0 1 0 (by decide)) + (-1/2 : ℝ) * (mo307106_swap2 U 0 1 0 0)

theorem mo307106_v0110 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 0 1 1 0 = -J U 0 1 0 1 := by
  linear_combination (1 : ℝ) * (mo307106_swap2 U 0 1 0 1)

theorem mo307106_v0112 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 0 1 1 2 = J U 0 1 0 1 := by
  linear_combination (1 : ℝ) * (mo307106_row U hU 0 1 1 (by decide)) + (-1 : ℝ) * (mo307106_swap2 U 0 1 0 1) + (-1/2 : ℝ) * (mo307106_swap2 U 0 1 1 1)

theorem mo307106_v0120 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 0 1 2 0 = J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_row U hU 0 1 0 (by decide)) + (1/2 : ℝ) * (mo307106_swap2 U 0 1 0 0) + (1 : ℝ) * (mo307106_swap2 U 0 1 2 0)

theorem mo307106_v0121 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 0 1 2 1 = -J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_row U hU 0 1 1 (by decide)) + (1 : ℝ) * (mo307106_swap2 U 0 1 0 1) + (1/2 : ℝ) * (mo307106_swap2 U 0 1 1 1) + (1 : ℝ) * (mo307106_swap2 U 0 1 2 1)

theorem mo307106_v0201 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 0 2 0 1 = -J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_col U hU 0 0 1 (by decide)) + (1/2 : ℝ) * (mo307106_swap1 U 0 0 0 1) + (1 : ℝ) * (mo307106_swap1 U 1 0 0 1) + (1 : ℝ) * (mo307106_swap1 U 2 0 0 1)

theorem mo307106_v0202 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 0 2 0 2 = J U 0 1 0 1 := by
  linear_combination (1 : ℝ) * (mo307106_row U hU 0 2 0 (by decide)) + (1 : ℝ) * (mo307106_col U hU 0 0 1 (by decide)) + (-1/2 : ℝ) * (mo307106_swap1 U 0 0 0 1) + (-1/2 : ℝ) * (mo307106_swap2 U 0 2 0 0) + (-1 : ℝ) * (mo307106_swap1 U 1 0 0 1) + (-1 : ℝ) * (mo307106_swap1 U 2 0 0 1)

theorem mo307106_v0210 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 0 2 1 0 = J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_col U hU 0 1 0 (by decide)) + (1/2 : ℝ) * (mo307106_swap1 U 0 0 1 0) + (-1 : ℝ) * (mo307106_swap2 U 0 1 0 1) + (1 : ℝ) * (mo307106_swap1 U 0 1 1 0) + (1 : ℝ) * (mo307106_swap1 U 2 0 1 0)

theorem mo307106_v0212 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 0 2 1 2 = -J U 0 1 0 1 := by
  linear_combination (1 : ℝ) * (mo307106_row U hU 1 0 1 (by decide)) + (-1 : ℝ) * (mo307106_col U hU 0 1 2 (by decide)) + (1/2 : ℝ) * (mo307106_swap1 U 0 0 1 2) + (1 : ℝ) * (mo307106_swap2 U 0 1 0 1) + (-1 : ℝ) * (mo307106_swap1 U 0 1 1 0) + (1 : ℝ) * (mo307106_swap1 U 0 2 1 2) + (-1/2 : ℝ) * (mo307106_swap2 U 1 0 1 1)

theorem mo307106_v0220 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 0 2 2 0 = -J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_row U hU 1 0 0 (by decide)) + (1 : ℝ) * (mo307106_col U hU 0 0 2 (by decide)) + (-1/2 : ℝ) * (mo307106_swap1 U 0 0 0 2) + (1 : ℝ) * (mo307106_swap2 U 0 2 0 2) + (1/2 : ℝ) * (mo307106_swap2 U 1 0 0 0) + (1 : ℝ) * (mo307106_swap1 U 1 0 0 1) + (-1 : ℝ) * (mo307106_swap1 U 2 0 0 2)

theorem mo307106_v0221 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 0 2 2 1 = J U 0 1 0 1 := by
  linear_combination (1 : ℝ) * (mo307106_row U hU 0 1 1 (by decide)) + (-1 : ℝ) * (mo307106_col U hU 0 2 1 (by decide)) + (1/2 : ℝ) * (mo307106_swap1 U 0 0 2 1) + (-1 : ℝ) * (mo307106_swap2 U 0 1 0 1) + (-1/2 : ℝ) * (mo307106_swap2 U 0 1 1 1) + (-1 : ℝ) * (mo307106_swap1 U 1 0 1 2) + (1 : ℝ) * (mo307106_swap2 U 1 0 2 1) + (1 : ℝ) * (mo307106_swap1 U 2 0 2 1)

theorem mo307106_v1001 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 1 0 0 1 = -J U 0 1 0 1 := by
  linear_combination (1 : ℝ) * (mo307106_swap1 U 0 1 0 1)

theorem mo307106_v1002 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 1 0 0 2 = J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_row U hU 0 1 0 (by decide)) + (1/2 : ℝ) * (mo307106_swap2 U 0 1 0 0) + (1 : ℝ) * (mo307106_swap1 U 1 0 0 2)

theorem mo307106_v1010 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 1 0 1 0 = J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_swap2 U 0 1 0 1) + (1 : ℝ) * (mo307106_swap1 U 1 0 1 0)

theorem mo307106_v1012 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 1 0 1 2 = -J U 0 1 0 1 := by
  linear_combination (1 : ℝ) * (mo307106_row U hU 1 0 1 (by decide)) + (1 : ℝ) * (mo307106_swap1 U 0 1 0 1) + (-1 : ℝ) * (mo307106_swap2 U 1 0 0 1) + (-1/2 : ℝ) * (mo307106_swap2 U 1 0 1 1)

theorem mo307106_v1020 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 1 0 2 0 = -J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_row U hU 1 0 0 (by decide)) + (1 : ℝ) * (mo307106_swap1 U 0 1 0 1) + (1/2 : ℝ) * (mo307106_swap2 U 1 0 0 0) + (1 : ℝ) * (mo307106_swap2 U 1 0 2 0)

theorem mo307106_v1021 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 1 0 2 1 = J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_row U hU 1 0 1 (by decide)) + (-1 : ℝ) * (mo307106_swap1 U 0 1 0 1) + (1 : ℝ) * (mo307106_swap2 U 1 0 1 0) + (1/2 : ℝ) * (mo307106_swap2 U 1 0 1 1) + (1 : ℝ) * (mo307106_swap2 U 1 0 2 1)

theorem mo307106_v1201 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 1 2 0 1 = J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_col U hU 1 0 1 (by decide)) + (1/2 : ℝ) * (mo307106_swap1 U 1 1 0 1) + (1 : ℝ) * (mo307106_swap1 U 2 1 0 1)

theorem mo307106_v1202 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 1 2 0 2 = -J U 0 1 0 1 := by
  linear_combination (1 : ℝ) * (mo307106_row U hU 0 1 0 (by decide)) + (-1 : ℝ) * (mo307106_col U hU 1 0 2 (by decide)) + (-1/2 : ℝ) * (mo307106_swap2 U 0 1 0 0) + (1/2 : ℝ) * (mo307106_swap1 U 1 1 0 2) + (1 : ℝ) * (mo307106_swap1 U 2 1 0 2)

theorem mo307106_v1210 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 1 2 1 0 = -J U 0 1 0 1 := by
  linear_combination (1 : ℝ) * (mo307106_col U hU 1 0 1 (by decide)) + (-1/2 : ℝ) * (mo307106_swap1 U 1 1 0 1) + (1 : ℝ) * (mo307106_swap2 U 1 2 0 1) + (-1 : ℝ) * (mo307106_swap1 U 2 1 0 1)

theorem mo307106_v1212 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 1 2 1 2 = J U 0 1 0 1 := by
  linear_combination (1 : ℝ) * (mo307106_row U hU 0 1 1 (by decide)) + (-1 : ℝ) * (mo307106_col U hU 1 1 2 (by decide)) + (-1 : ℝ) * (mo307106_swap2 U 0 1 0 1) + (-1/2 : ℝ) * (mo307106_swap2 U 0 1 1 1) + (1/2 : ℝ) * (mo307106_swap1 U 1 1 1 2) + (1 : ℝ) * (mo307106_swap1 U 1 2 1 2)

theorem mo307106_v1220 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 1 2 2 0 = J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_row U hU 1 2 0 (by decide)) + (-1 : ℝ) * (mo307106_col U hU 1 0 1 (by decide)) + (1/2 : ℝ) * (mo307106_swap1 U 1 1 0 1) + (1/2 : ℝ) * (mo307106_swap2 U 1 2 0 0) + (1 : ℝ) * (mo307106_swap2 U 1 2 2 0) + (1 : ℝ) * (mo307106_swap1 U 2 1 0 1)

theorem mo307106_v1221 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 1 2 2 1 = -J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_row U hU 1 2 1 (by decide)) + (1 : ℝ) * (mo307106_col U hU 1 0 1 (by decide)) + (-1/2 : ℝ) * (mo307106_swap1 U 1 1 0 1) + (-1 : ℝ) * (mo307106_swap1 U 1 2 0 1) + (1 : ℝ) * (mo307106_swap2 U 1 2 0 1) + (1/2 : ℝ) * (mo307106_swap2 U 1 2 1 1) + (1 : ℝ) * (mo307106_swap2 U 1 2 2 1)

theorem mo307106_v2001 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 2 0 0 1 = J U 0 1 0 1 := by
  linear_combination (1 : ℝ) * (mo307106_col U hU 0 0 1 (by decide)) + (-1/2 : ℝ) * (mo307106_swap1 U 0 0 0 1) + (-1 : ℝ) * (mo307106_swap1 U 0 1 0 1)

theorem mo307106_v2002 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 2 0 0 2 = -J U 0 1 0 1 := by
  linear_combination (1 : ℝ) * (mo307106_row U hU 2 0 0 (by decide)) + (-1 : ℝ) * (mo307106_col U hU 0 0 1 (by decide)) + (1/2 : ℝ) * (mo307106_swap1 U 0 0 0 1) + (1 : ℝ) * (mo307106_swap1 U 1 0 0 1) + (-1/2 : ℝ) * (mo307106_swap2 U 2 0 0 0)

theorem mo307106_v2010 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 2 0 1 0 = -J U 0 1 0 1 := by
  linear_combination (1 : ℝ) * (mo307106_col U hU 0 1 0 (by decide)) + (-1/2 : ℝ) * (mo307106_swap1 U 0 0 1 0) + (1 : ℝ) * (mo307106_swap2 U 0 1 0 1) + (-1 : ℝ) * (mo307106_swap1 U 1 0 1 0)

theorem mo307106_v2012 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 2 0 1 2 = J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_row U hU 1 0 1 (by decide)) + (1 : ℝ) * (mo307106_col U hU 0 1 2 (by decide)) + (-1/2 : ℝ) * (mo307106_swap1 U 0 0 1 2) + (-1 : ℝ) * (mo307106_swap2 U 0 1 0 1) + (1 : ℝ) * (mo307106_swap1 U 0 1 1 0) + (1/2 : ℝ) * (mo307106_swap2 U 1 0 1 1)

theorem mo307106_v2020 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 2 0 2 0 = J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_row U hU 0 1 0 (by decide)) + (1 : ℝ) * (mo307106_col U hU 0 2 0 (by decide)) + (-1/2 : ℝ) * (mo307106_swap1 U 0 0 2 0) + (1/2 : ℝ) * (mo307106_swap2 U 0 1 0 0) + (-1 : ℝ) * (mo307106_swap1 U 0 1 2 0) + (1 : ℝ) * (mo307106_swap2 U 0 1 2 0)

theorem mo307106_v2021 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 2 0 2 1 = -J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_row U hU 0 1 1 (by decide)) + (1 : ℝ) * (mo307106_col U hU 0 2 1 (by decide)) + (-1/2 : ℝ) * (mo307106_swap1 U 0 0 2 1) + (1 : ℝ) * (mo307106_swap2 U 0 1 1 0) + (1/2 : ℝ) * (mo307106_swap2 U 0 1 1 1) + (-1 : ℝ) * (mo307106_swap1 U 0 1 2 1) + (1 : ℝ) * (mo307106_swap2 U 0 1 2 1)

theorem mo307106_v2101 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 2 1 0 1 = -J U 0 1 0 1 := by
  linear_combination (1 : ℝ) * (mo307106_col U hU 1 0 1 (by decide)) + (-1/2 : ℝ) * (mo307106_swap1 U 1 1 0 1)

theorem mo307106_v2102 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 2 1 0 2 = J U 0 1 0 1 := by
  linear_combination (1 : ℝ) * (mo307106_row U hU 2 1 0 (by decide)) + (-1 : ℝ) * (mo307106_col U hU 1 0 1 (by decide)) + (1/2 : ℝ) * (mo307106_swap1 U 1 1 0 1) + (-1/2 : ℝ) * (mo307106_swap2 U 2 1 0 0)

theorem mo307106_v2110 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 2 1 1 0 = J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_col U hU 1 0 1 (by decide)) + (1/2 : ℝ) * (mo307106_swap1 U 1 1 0 1) + (1 : ℝ) * (mo307106_swap2 U 2 1 1 0)

theorem mo307106_v2112 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 2 1 1 2 = -J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_row U hU 0 1 1 (by decide)) + (1 : ℝ) * (mo307106_col U hU 1 1 2 (by decide)) + (1 : ℝ) * (mo307106_swap2 U 0 1 1 0) + (1/2 : ℝ) * (mo307106_swap2 U 0 1 1 1) + (-1/2 : ℝ) * (mo307106_swap1 U 1 1 1 2)

theorem mo307106_v2120 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 2 1 2 0 = -J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_row U hU 2 1 0 (by decide)) + (1 : ℝ) * (mo307106_col U hU 1 0 1 (by decide)) + (-1/2 : ℝ) * (mo307106_swap1 U 1 1 0 1) + (1/2 : ℝ) * (mo307106_swap2 U 2 1 0 0) + (1 : ℝ) * (mo307106_swap2 U 2 1 0 2)

theorem mo307106_v2121 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    J U 2 1 2 1 = J U 0 1 0 1 := by
  linear_combination (-1 : ℝ) * (mo307106_row U hU 2 1 1 (by decide)) + (-1 : ℝ) * (mo307106_col U hU 1 0 1 (by decide)) + (1/2 : ℝ) * (mo307106_swap1 U 1 1 0 1) + (1 : ℝ) * (mo307106_swap2 U 2 1 0 1) + (1/2 : ℝ) * (mo307106_swap2 U 2 1 1 1) + (1 : ℝ) * (mo307106_swap2 U 2 1 2 1)

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_307106.main := by
  intro U hU i j k l hij hkl
  refine ⟨?_, ?_, ?_, fun t => ?_, fun t => ?_⟩
  all_goals (rcases mo307106_cases i with rfl | rfl | rfl <;>
    rcases mo307106_cases j with rfl | rfl | rfl <;>
    rcases mo307106_cases k with rfl | rfl | rfl <;>
    rcases mo307106_cases l with rfl | rfl | rfl)
  all_goals (try rcases mo307106_cases t with rfl | rfl | rfl)
  all_goals (simp only [Fin.isValue, Fin.reduceAdd, ne_eq,
    not_true_eq_false, neg_neg, IsEmpty.forall_iff, false_implies, not_false_eq_true,
    mo307106_v0102 U hU, mo307106_v0110 U hU, mo307106_v0112 U hU, mo307106_v0120 U hU, mo307106_v0121 U hU, mo307106_v0201 U hU, mo307106_v0202 U hU, mo307106_v0210 U hU, mo307106_v0212 U hU, mo307106_v0220 U hU, mo307106_v0221 U hU, mo307106_v1001 U hU, mo307106_v1002 U hU, mo307106_v1010 U hU, mo307106_v1012 U hU, mo307106_v1020 U hU, mo307106_v1021 U hU, mo307106_v1201 U hU, mo307106_v1202 U hU, mo307106_v1210 U hU, mo307106_v1212 U hU, mo307106_v1220 U hU, mo307106_v1221 U hU, mo307106_v2001 U hU, mo307106_v2002 U hU, mo307106_v2010 U hU, mo307106_v2012 U hU, mo307106_v2020 U hU, mo307106_v2021 U hU, mo307106_v2101 U hU, mo307106_v2102 U hU, mo307106_v2110 U hU, mo307106_v2112 U hU, mo307106_v2120 U hU, mo307106_v2121 U hU] at hij hkl ⊢)
