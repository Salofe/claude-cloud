import OMAStatements.S_mo_206998

/-! Proof for the MO 206998 statement: `minimizer p = 0`, so every term on the left is
`(0 * a i).val = 0`, and the left supremum is `0`. -/

theorem OMA.solution : type_of% @OMA.S_mo_206998.main := by
  intro p n _ a c
  have h : Finset.univ.sup (fun i => (OMA.S_mo_206998.minimizer p * a i).val) = 0 := by
    simp [OMA.S_mo_206998.minimizer]
  rw [h]
  exact Nat.zero_le _
