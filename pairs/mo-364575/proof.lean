import OMAStatements.S_mo_364575

open OMA.S_mo_364575 in
open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_364575.main := by
  refine ⟨0, fun n => {n}, fun m => if m = 0 then Set.univ else ∅, ⟨rfl, ?_⟩,
    ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro a b
    exact Set.singleton_add_singleton
  · simp
  · intro a b x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · simp [ha, hb]
      · simp [hb] at hz
    · simp [ha] at hy
  · intro n
    simp
  · intro K _ hG m
    by_cases hm : m = 0
    · subst hm
      intro x _
      have := hG x
      simp only [AddMonoidHom.zero_apply, Set.singleton_subset_iff] at this
      exact this
    · simp [hm]
  · rintro ⟨h0, _⟩
    simp only [if_true] at h0
    have : (1 : ℤ) ∈ (Set.univ : Set ℤ) := Set.mem_univ 1
    rw [h0] at this
    simp at this
  · rintro ⟨K, ⟨hK0, _⟩, hG, _⟩
    have := hG 1
    simp only [AddMonoidHom.zero_apply, Set.singleton_subset_iff, hK0] at this
    simp at this
