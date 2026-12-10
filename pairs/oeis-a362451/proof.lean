import OMAStatements.S_oeis_a362451

/-! Proof for the A362451 statement: the listed values are a finite computation (divisor sums up
to 160 and iterated absolute differences), checked by the kernel. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a362451.main := by
  decide +kernel
