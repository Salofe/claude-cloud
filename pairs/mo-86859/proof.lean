import OMAStatements.S_mo_86859

/-! Proof for MO 86859: a graph is 2-colorable iff every closed walk has even length; this is
Mathlib's `SimpleGraph.two_colorable_iff_forall_loop_even`. -/

theorem OMA.solution : type_of% @OMA.S_mo_86859.main := fun _ =>
  SimpleGraph.two_colorable_iff_forall_loop_even
