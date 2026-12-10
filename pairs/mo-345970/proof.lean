import OMAStatements.S_mo_345970
import Mathlib

/-! All claims are finite computations with the explicit mass functions; the series has finite support. -/

open OMA.S_mo_345970 in
theorem OMA.solution : type_of% @OMA.S_mo_345970.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulliHalf, binomPMF]
    rcases k with _ | _ | _ | k <;> norm_num [Nat.choose]
  · intro k
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulliHalf, binomPMF]
    rcases k with _ | _ | k <;> norm_num
  · rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, bernoulliHalf]
      norm_num
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp only [bernoulliHalf]
      rw [if_neg (by omega), if_neg (by omega)]
  · intro k
    simp only [bernoulliHalf]
    split_ifs <;> norm_num
  · simp [bernoulliHalf]
  · funext k
    simp only [binomPMF, bernoulliHalf]
    rcases k with _ | _ | k <;> norm_num
