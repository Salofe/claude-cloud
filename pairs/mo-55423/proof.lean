import OMAStatements.S_mo_55423
import Mathlib


namespace OMA.Helpers.Mo55423
open OMA.S_mo_55423

theorem rank_zero_of_all_torsion (E : WeierstrassCurve ℚ)
    (h : ∀ P : E.toAffine.Point, P ∈ AddCommGroup.torsion E.toAffine.Point) :
    mwRank E = 0 := by
  unfold mwRank
  have hs : Subsingleton (E.toAffine.Point ⧸ AddCommGroup.torsion E.toAffine.Point) := by
    constructor
    intro x y
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      induction y using QuotientAddGroup.induction_on with
      | H b =>
        rw [QuotientAddGroup.eq]
        exact h _
  exact rank_subsingleton' ℤ _

end OMA.Helpers.Mo55423

open OMA.Helpers.Mo55423 in
theorem OMA.solution : type_of% @OMA.S_mo_55423.main := by
  intro E _ h2
  by_contra hall
  push Not at hall
  have h0 := rank_zero_of_all_torsion E hall
  rw [h0] at h2
  exact absurd h2 (by norm_num)
