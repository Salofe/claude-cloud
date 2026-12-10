import OMAStatements.S_mo_106359
import Mathlib

namespace OMA.Helpers

def mo106359_m0 (r : ℕ) : ℤ := if r = 3 then -3 else -1
def mo106359_m1 (r : ℕ) : ℤ := if r = 19 then -1 else 1
def mo106359_m2 (r : ℕ) : ℤ := if r = 7 then 1 else if r = 19 then 3 else 0
def mo106359_m3 (r : ℕ) : ℤ := if r = 7 then -1 else if r = 11 then 2 else if r = 19 then 1 else 0

theorem mo106359_list : ∀ p : ℕ, p.Prime → p % 4 = 3 → p ≠ 3 → p < 100 →
    p ∈ [7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83] := by
  intro p hp h4 h3 h100
  interval_cases p
  all_goals first
    | omega
    | (exfalso; revert hp; norm_num; done)
    | simp

set_option maxHeartbeats 4000000 in
theorem mo106359_table : ∀ p ∈ [7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83],
    OMA.S_mo_106359.Sig p 1 2 1 1 = mo106359_m0 (p % 8) * OMA.S_mo_106359.h p ∧
    OMA.S_mo_106359.Sig p 0 1 1 6 = mo106359_m1 (p % 24) * OMA.S_mo_106359.h p ∧
    OMA.S_mo_106359.Sig p 1 6 1 3 = mo106359_m2 (p % 24) * OMA.S_mo_106359.h p ∧
    OMA.S_mo_106359.Sig p 1 3 1 2 = mo106359_m3 (p % 24) * OMA.S_mo_106359.h p := by
  decide +kernel

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_106359.main :=
  ⟨mo106359_m0, mo106359_m1, mo106359_m2, mo106359_m3,
    fun p hp h4 h3 h100 => mo106359_table p (mo106359_list p hp h4 h3 h100)⟩
