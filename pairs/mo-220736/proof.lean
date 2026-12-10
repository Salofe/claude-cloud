import OMAStatements.S_mo_220736

namespace OMA.Helpers

open OMA.S_mo_220736

theorem mo220736_le_bound {v e t : ℕ} (s d : Fin e → Fin v) (n : Fin t → Fin e → ℕ)
    (m : Trace e t → ℕ) (h : Explains s d n m) (r : Trace e t) : m r ≤ bound n := by
  by_cases h0 : m r = 0
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨⟨i, hi⟩, -, -⟩ := h.1 r h0
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hi
  have h1 : m r ≤ ∑ r' : Trace e t, (if r' i = some a then m r' else 0) := by
    have := Finset.single_le_sum (f := fun r' : Trace e t => if r' i = some a then m r' else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    simpa [ha] using this
  rw [h.2 i a] at h1
  have h2 : n i a ≤ ∑ b, n i b :=
    Finset.single_le_sum (f := fun b => n i b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have h3 : ∑ b, n i b ≤ bound n :=
    Finset.single_le_sum (f := fun j => ∑ b, n j b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem mo220736_iff {v e t : ℕ} (s d : Fin e → Fin v) (n : Fin t → Fin e → ℕ)
    (m : Trace e t → ℕ) : m ∈ generate s d n ↔ Explains s d n m := by
  unfold generate
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [Finset.mem_image]
    refine ⟨fun r => ⟨m r, Nat.lt_succ_of_le (mo220736_le_bound s d n m h r)⟩,
      Finset.mem_univ _, ?_⟩
    rfl

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_220736.main := by
  intro v e t s d n m
  exact OMA.Helpers.mo220736_iff s d n m
