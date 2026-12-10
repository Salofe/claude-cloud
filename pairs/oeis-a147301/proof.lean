import OMAStatements.S_oeis_a147301

namespace OMA.Helpers

open OMA.S_oeis_a147301

theorem a147301_symm (n m : ℕ) (h : m ≤ n) : score n m = score n (n - m) := by
  unfold score
  rw [Nat.sub_sub_self h]
  congr 1
  ring

theorem a147301_spec (n : ℕ) (hn : 2 ≤ n) :
    a n ∈ candidates n ∧ score n (a n) = (candidates n).sup (score n) ∧
    ∀ m ∈ candidates n, score n m = (candidates n).sup (score n) → a n ≤ m := by
  have hne : (candidates n).Nonempty :=
    ⟨1, by simp only [candidates, Finset.mem_Icc]; omega⟩
  obtain ⟨m0, hm0, hm0eq⟩ := Finset.exists_mem_eq_sup _ hne (score n)
  have ht : ((candidates n).filter (fun m => score n m = (candidates n).sup (score n))).Nonempty :=
    ⟨m0, Finset.mem_filter.mpr ⟨hm0, hm0eq.symm⟩⟩
  have ha : a n = ((candidates n).filter
      (fun m => score n m = (candidates n).sup (score n))).min' ht := by
    simp only [a, dif_pos ht]
  have hmem := Finset.min'_mem _ ht
  rw [← ha, Finset.mem_filter] at hmem
  refine ⟨hmem.1, hmem.2, ?_⟩
  intro m hm hs
  rw [ha]
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hm, hs⟩)

theorem a147301_main (n : ℕ) (hn : 2 ≤ n) :
    0 < a n ∧ a n < n ∧
    (∀ m : ℕ, 0 < m → m < n → score n m ≤ score n (a n)) ∧
    (∀ m : ℕ, 0 < m → m < n → score n m = score n (a n) → a n ≤ m) := by
  obtain ⟨h1, h2, h3⟩ := a147301_spec n hn
  have hb : 1 ≤ a n ∧ a n ≤ n / 2 := by
    simpa only [candidates, Finset.mem_Icc] using h1
  have key : ∀ m, 0 < m → m < n → ∃ m' ∈ candidates n, score n m = score n m' ∧
      (m ≤ n / 2 → m' = m) := by
    intro m hm0 hmn
    by_cases hle : m ≤ n / 2
    · exact ⟨m, by simp only [candidates, Finset.mem_Icc]; omega, rfl, fun _ => rfl⟩
    · refine ⟨n - m, by simp only [candidates, Finset.mem_Icc]; omega,
        a147301_symm n m hmn.le, fun h => absurd h hle⟩
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro m hm0 hmn
    obtain ⟨m', hm', he, -⟩ := key m hm0 hmn
    rw [he, h2]
    exact Finset.le_sup hm'
  · intro m hm0 hmn hs
    by_cases hle : m ≤ n / 2
    · exact h3 m (by simp only [candidates, Finset.mem_Icc]; omega) (hs.trans h2)
    · omega

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a147301.main := by
  intro n hn
  exact OMA.Helpers.a147301_main n hn
