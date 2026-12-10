import OMAStatements.S_mo_370785

namespace OMA.Helpers

open OMA.S_mo_370785

theorem mo370785_le {X : Type*} (f : X → ℝ) (a : ℕ → X) : ∀ n, bestIndex f a n ≤ n := by
  intro n
  induction n with
  | zero => simp [bestIndex]
  | succ n ih =>
    simp only [bestIndex]
    split_ifs <;> omega

theorem mo370785_min {X : Type*} (f : X → ℝ) (a : ℕ → X) :
    ∀ n k, k ≤ n → f (a (bestIndex f a n)) ≤ f (a k) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    simp [bestIndex]
  | succ n ih =>
    intro k hk
    simp only [bestIndex]
    split_ifs with h
    · rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
      · exact h.le.trans (ih k (by omega))
      · have : k = n + 1 := by omega
        subst this; exact le_rfl
    · push Not at h
      rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
      · exact ih k (by omega)
      · have : k = n + 1 := by omega
        subst this; exact h

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_370785.main := by
  intro X _ f a hf ha
  refine ⟨OMA.Helpers.mo370785_le f a, OMA.Helpers.mo370785_min f a, ?_⟩
  rintro t ⟨x, hx⟩
  have hopen : IsOpen {y | f y < t} := isOpen_lt hf continuous_const
  obtain ⟨k, hk⟩ := ha.exists_mem_open hopen ⟨x, hx⟩
  exact ⟨k, fun n hn => lt_of_le_of_lt (OMA.Helpers.mo370785_min f a n k hn) hk⟩
