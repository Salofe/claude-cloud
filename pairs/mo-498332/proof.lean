import OMAStatements.S_mo_498332
import Mathlib

/-!
Proof for mo-498332. A functor is a left adjoint exactly when every costructured arrow
category over it has a terminal object. Two right adjoints of the same functor are
naturally isomorphic, so their values at each object are isomorphic, hence equal in a
skeletal category.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_498332.main := by
  intro C D _ _ hC _ L
  refine ⟨isLeftAdjoint_iff_hasTerminal_costructuredArrow, fun R S h1 h2 Y => ?_⟩
  exact hC ⟨(h1.rightAdjointUniq h2).app Y⟩
