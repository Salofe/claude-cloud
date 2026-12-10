import OMAStatements.S_mo_177671
import Mathlib


namespace OMA.Helpers.Mo177671
open OMA.S_mo_177671

theorem models_iff (G : Type) [Group G] : ctClause.Models G ↔ CT G := by
  constructor
  · intro h x hx y z hxy hxz
    have := h (fun n => if n = 0 then x else if n = 1 then y else z)
    simp [ctClause, Equation.Holds, Term.eval] at this
    tauto
  · intro h v
    simp only [ctClause, Equation.Holds, Term.eval, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]
    by_cases h0 : v 0 = 1
    · left; left; exact h0
    · by_cases h1 : v 0 * v 1 = v 1 * v 0
      · by_cases h2 : v 0 * v 2 = v 2 * v 0
        · left; right; exact h (v 0) h0 (v 1) (v 2) h1 h2
        · right; right; exact h2
      · right; left; exact h1

theorem abelian_ct (G : Type) [Group G] (h : Abelian G) : CT G :=
  fun _ _ y z _ _ => h y z

theorem prod_ct (G H : Type) [Group G] [Group H] [Nontrivial G] [Nontrivial H] :
    CT (G × H) ↔ Abelian G ∧ Abelian H := by
  constructor
  · intro h
    obtain ⟨g0, hg0⟩ := exists_ne (1 : G)
    obtain ⟨h0, hh0⟩ := exists_ne (1 : H)
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · have hx : ((1 : G), h0) ≠ 1 := by
        intro e; exact hh0 (congrArg Prod.snd e)
      have := h ((1 : G), h0) hx (a, 1) (b, 1) (by simp) (by simp)
      exact congrArg Prod.fst this
    · have hx : (g0, (1 : H)) ≠ 1 := by
        intro e; exact hg0 (congrArg Prod.fst e)
      have := h (g0, (1 : H)) hx (1, a) (1, b) (by simp) (by simp)
      exact congrArg Prod.snd this
  · rintro ⟨hG, hH⟩
    apply abelian_ct
    intro x y
    exact Prod.ext (hG _ _) (hH _ _)

end OMA.Helpers.Mo177671

open OMA.Helpers.Mo177671 in
theorem OMA.solution : type_of% @OMA.S_mo_177671.main := by
  refine ⟨?_, models_iff, abelian_ct, prod_ct⟩
  simp [OMA.S_mo_177671.Clause.SourceHorn, OMA.S_mo_177671.ctClause]
