import OMAStatements.S_mo_455218
import Mathlib

/-! A finite check: for each `n ∈ {1,2,3}` and each binary word of length `n`, the kernel finds an occurrence. -/

theorem OMA.solution : type_of% @OMA.S_mo_455218.main := by
  intro n h1 h3
  interval_cases n <;> decide
