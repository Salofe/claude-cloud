import OMAStatements.S_mo_247474
import Mathlib

/-! Each `delta` term is a discrete metric, so the sum is a pseudometric. A model category structure
is determined by its three morphism classes (all other fields are propositions), so distance zero
forces equality. -/

open CategoryTheory HomotopicalAlgebra OMA.S_mo_247474

namespace OMA.Helpers

theorem delta_nonneg247474 {α : Sort*} (a b : α) : 0 ≤ delta a b := by
  unfold delta; split_ifs <;> norm_num

theorem delta_le247474 {α : Sort*} (a b : α) : delta a b ≤ 1 := by
  unfold delta; split_ifs <;> norm_num

theorem delta_eq_zero247474 {α : Sort*} (a b : α) : delta a b = 0 ↔ a = b := by
  unfold delta; split_ifs with h <;> simp [h]

theorem delta_symm247474 {α : Sort*} (a b : α) : delta a b = delta b a := by
  unfold delta; split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

theorem delta_tri247474 {α : Sort*} (a b c : α) : delta a c ≤ delta a b + delta b c := by
  by_cases h1 : a = b
  · subst h1; have := delta_nonneg247474 a a; linarith
  · have h2 : delta a b = 1 := by unfold delta; rw [if_neg h1]
    have := delta_le247474 a c; have := delta_nonneg247474 b c; linarith

theorem ext247474 {C : Type*} [Category C] (a b : ModelCategory C)
    (h1 : a.categoryWithWeakEquivalences = b.categoryWithWeakEquivalences)
    (h2 : a.categoryWithCofibrations = b.categoryWithCofibrations)
    (h3 : a.categoryWithFibrations = b.categoryWithFibrations) : a = b := by
  cases a; cases b
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_247474.main := by
  intro C _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    unfold distance
    have := OMA.Helpers.delta_nonneg247474 a.categoryWithWeakEquivalences
      b.categoryWithWeakEquivalences
    have := OMA.Helpers.delta_nonneg247474 a.categoryWithCofibrations b.categoryWithCofibrations
    have := OMA.Helpers.delta_nonneg247474 a.categoryWithFibrations b.categoryWithFibrations
    linarith
  · intro a b
    unfold distance
    constructor
    · intro h
      have n1 := OMA.Helpers.delta_nonneg247474 a.categoryWithWeakEquivalences
        b.categoryWithWeakEquivalences
      have n2 := OMA.Helpers.delta_nonneg247474 a.categoryWithCofibrations
        b.categoryWithCofibrations
      have n3 := OMA.Helpers.delta_nonneg247474 a.categoryWithFibrations b.categoryWithFibrations
      exact OMA.Helpers.ext247474 a b
        ((OMA.Helpers.delta_eq_zero247474 _ _).mp (by linarith))
        ((OMA.Helpers.delta_eq_zero247474 _ _).mp (by linarith))
        ((OMA.Helpers.delta_eq_zero247474 _ _).mp (by linarith))
    · rintro rfl
      simp [(OMA.Helpers.delta_eq_zero247474 _ _).mpr rfl]
  · intro a b
    unfold distance
    rw [OMA.Helpers.delta_symm247474 a.categoryWithWeakEquivalences,
      OMA.Helpers.delta_symm247474 a.categoryWithCofibrations,
      OMA.Helpers.delta_symm247474 a.categoryWithFibrations]
  · intro a b c
    unfold distance
    have := OMA.Helpers.delta_tri247474 a.categoryWithWeakEquivalences
      b.categoryWithWeakEquivalences c.categoryWithWeakEquivalences
    have := OMA.Helpers.delta_tri247474 a.categoryWithCofibrations
      b.categoryWithCofibrations c.categoryWithCofibrations
    have := OMA.Helpers.delta_tri247474 a.categoryWithFibrations
      b.categoryWithFibrations c.categoryWithFibrations
    linarith
