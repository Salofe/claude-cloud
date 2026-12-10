import OMAStatements.S_mo_247474
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_247474

theorem m247_delta_nonneg {α : Sort*} (a b : α) : 0 ≤ delta a b := by
  unfold delta; split_ifs <;> norm_num

theorem m247_delta_eq_zero {α : Sort*} (a b : α) : delta a b = 0 ↔ a = b := by
  unfold delta; split_ifs with h <;> simp [h]

theorem m247_delta_symm {α : Sort*} (a b : α) : delta a b = delta b a := by
  unfold delta
  by_cases h : a = b
  · subst h; rfl
  · have h' : ¬ b = a := fun e => h e.symm
    simp [h, h']

theorem m247_delta_tri {α : Sort*} (a b c : α) : delta a c ≤ delta a b + delta b c := by
  unfold delta
  by_cases hac : a = c
  · subst hac
    rw [if_pos rfl]
    split_ifs <;> norm_num
  · by_cases hab : a = b
    · subst hab
      simp [hac]
    · simp only [hac, hab, if_false]
      split_ifs <;> norm_num

end OMA.Helpers

open OMA.Helpers OMA.S_mo_247474 in
theorem OMA.solution : type_of% @OMA.S_mo_247474.main := by
  intro C _ _ _
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b c => ?_⟩
  · unfold distance
    have := m247_delta_nonneg a.categoryWithWeakEquivalences b.categoryWithWeakEquivalences
    have := m247_delta_nonneg a.categoryWithCofibrations b.categoryWithCofibrations
    have := m247_delta_nonneg a.categoryWithFibrations b.categoryWithFibrations
    linarith
  · constructor
    · intro h
      unfold distance at h
      have h1 := m247_delta_nonneg a.categoryWithWeakEquivalences b.categoryWithWeakEquivalences
      have h2 := m247_delta_nonneg a.categoryWithCofibrations b.categoryWithCofibrations
      have h3 := m247_delta_nonneg a.categoryWithFibrations b.categoryWithFibrations
      have e1 := (m247_delta_eq_zero _ _).mp (by linarith :
        delta a.categoryWithWeakEquivalences b.categoryWithWeakEquivalences = 0)
      have e2 := (m247_delta_eq_zero _ _).mp (by linarith :
        delta a.categoryWithCofibrations b.categoryWithCofibrations = 0)
      have e3 := (m247_delta_eq_zero _ _).mp (by linarith :
        delta a.categoryWithFibrations b.categoryWithFibrations = 0)
      cases a
      cases b
      simp only at e1 e2 e3
      subst e1 e2 e3
      rfl
    · rintro rfl
      unfold distance
      simp [(m247_delta_eq_zero _ _).mpr rfl]
  · unfold distance
    rw [m247_delta_symm a.categoryWithWeakEquivalences, m247_delta_symm a.categoryWithCofibrations,
      m247_delta_symm a.categoryWithFibrations]
  · unfold distance
    have := m247_delta_tri a.categoryWithWeakEquivalences b.categoryWithWeakEquivalences
      c.categoryWithWeakEquivalences
    have := m247_delta_tri a.categoryWithCofibrations b.categoryWithCofibrations
      c.categoryWithCofibrations
    have := m247_delta_tri a.categoryWithFibrations b.categoryWithFibrations
      c.categoryWithFibrations
    linarith
