import OMAStatements.S_mo_76941
import Mathlib

/-! For `i + 1 < n` the condition says `i` and `i + 1` have different parity, which always holds. The only other
index is `i = n - 1`, whose successor is `0` modulo `n`: the condition there says `(n - 1) % 2 ≠ 0`, that is, `n`
is even. -/

theorem OMA.solution : type_of% @OMA.S_mo_76941.main := by
  intro n hn
  constructor
  · intro h
    have h1 := h (n - 1) (by omega)
    have e : n - 1 + 1 = n := by omega
    rw [e, Nat.mod_self] at h1
    omega
  · intro h i hi
    rcases Nat.lt_or_ge (i + 1) n with h2 | h2
    · rw [Nat.mod_eq_of_lt h2]
      omega
    · have e : i + 1 = n := by omega
      rw [e, Nat.mod_self]
      omega
