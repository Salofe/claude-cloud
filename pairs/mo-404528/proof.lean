import OMAStatements.S_mo_404528
import Mathlib

/-! If `a + b < n` the remainder is `a + b`; otherwise `n ≤ a + b < 2n` and the remainder is `a + b - n`. -/

theorem OMA.solution : type_of% @OMA.S_mo_404528.main := by
  intro n a b hn ha hb
  have hn' : (n : ℝ) ≠ 0 := by positivity
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h]
    push_cast
    rw [add_div]
  · have e : (a + b) % n = a + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e, Nat.cast_sub (by omega)]
    push_cast
    field_simp
