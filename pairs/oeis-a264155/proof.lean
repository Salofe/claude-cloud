import OMAStatements.S_oeis_a264155

namespace OMA.Helpers

open OMA.S_oeis_a264155

theorem a264155_no (m : ℕ) (h : Qualifies 2 m) : False := by
  obtain ⟨hm, h2, hleast⟩ := h
  obtain ⟨-, hd⟩ := h2
  by_cases h1 : m = 1
  · subst h1
    have : 2 ≤ 1 := hleast ⟨by norm_num, by simp⟩
    omega
  · have hσ : m + 1 ≤ ∑ d ∈ m.divisors, d := by
      have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
        · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
      have := Finset.sum_le_sum_of_subset hsub (f := id)
      rw [Finset.sum_pair (by omega)] at this
      simpa [add_comm] using this
    have hle := Nat.le_of_dvd hm hd
    have : m + 1 ≤ (∑ d ∈ m.divisors, d) ^ 2 := by nlinarith
    omega

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a264155.main) := by
  rintro ⟨h, -⟩
  obtain ⟨a, ha, -⟩ := h 2 (by norm_num)
  exact OMA.Helpers.a264155_no a ha
