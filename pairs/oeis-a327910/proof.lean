import OMAStatements.S_oeis_a327910

/-! Proof for the A327910 statement: the twelve listed rows are a finite computation (primality of
odd numbers up to 23), checked by the kernel. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a327910.main := by
  decide +kernel
