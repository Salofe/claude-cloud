import OMAStatements.S_oeis_a308344

namespace OMA.Helpers

open OMA.S_oeis_a308344

theorem a308344_char (q : ℕ) :
    IsLesserTwinPrime q ↔ q = 3 ∨ ∃ j, IsTwinRank j ∧ q = 6 * j - 1 := by
  constructor
  · rintro ⟨hq, hq2⟩
    by_cases h3 : q = 3
    · exact Or.inl h3
    right
    have hq5 : 5 ≤ q := by
      have := hq.two_le
      rcases (show q = 2 ∨ q = 4 ∨ 5 ≤ q by omega) with h | h | h
      · subst h; norm_num at hq2
      · subst h; norm_num at hq
      · exact h
    have h2 : q % 2 = 1 := by
      rcases Nat.even_or_odd q with he | ho
      · exact absurd (hq.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp he)) (by omega)
      · exact Nat.odd_iff.mp ho
    have h3' : q % 3 ≠ 0 := by
      intro h
      have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    have h3'' : (q + 2) % 3 ≠ 0 := by
      intro h
      have := hq2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    have h6 : q % 6 = 5 := by
      have := Nat.mod_lt q (show 6 > 0 by norm_num)
      have e2 : q % 2 = q % 6 % 2 := (Nat.mod_mod_of_dvd q (by norm_num)).symm
      have e3 : q % 3 = q % 6 % 3 := (Nat.mod_mod_of_dvd q (by norm_num)).symm
      have e4 : (q + 2) % 3 = (q % 6 + 2) % 3 := by omega
      interval_cases h : q % 6 <;> simp_all
    refine ⟨(q + 1) / 6, ⟨by omega, ?_, ?_⟩, by omega⟩
    · rw [show 6 * ((q + 1) / 6) - 1 = q by omega]; exact hq
    · rw [show 6 * ((q + 1) / 6) + 1 = q + 2 by omega]; exact hq2
  · rintro (rfl | ⟨j, ⟨hj1, hj2, hj3⟩, rfl⟩)
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨hj2, by rw [show 6 * j - 1 + 2 = 6 * j + 1 by omega]; exact hj3⟩

/-- `6 j - 1`, truncated at `0`. -/
def a308344G (j : ℕ) : ℕ := 6 * j - 1

theorem a308344G_inj : Function.Injective a308344G := by
  intro a b h
  simp only [a308344G] at h
  omega

open Classical in
theorem a308344_count (m : ℕ) (hm : 1 ≤ m) :
    Nat.count IsLesserTwinPrime (6 * m - 1) = Nat.count IsTwinRank m + 1 := by
  classical
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have e : (Finset.range (6 * m - 1)).filter IsLesserTwinPrime =
      insert 3 (((Finset.range m).filter IsTwinRank).image a308344G) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image,
      a308344_char, a308344G]
    constructor
    · rintro ⟨hq, rfl | ⟨j, hj, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, ⟨by have := hj.1; omega, hj⟩, rfl⟩
    · rintro (rfl | ⟨j, ⟨hjm, hj⟩, rfl⟩)
      · exact ⟨by omega, Or.inl rfl⟩
      · exact ⟨by have := hj.1; omega, Or.inr ⟨j, hj, rfl⟩⟩
  rw [e, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ a308344G_inj]
  simp only [Finset.mem_image, Finset.mem_filter, a308344G, not_exists, not_and]
  intro j _ _
  omega

theorem a308344_nth (k : ℕ) :
    Nat.nth IsLesserTwinPrime (k + 1) = 6 * Nat.nth IsTwinRank k - 1 := by
  classical
  by_cases hk : ∀ hf : (Set.ofPred IsTwinRank).Finite, k < hf.toFinset.card
  · have hR := Nat.nth_mem k hk
    set m := Nat.nth IsTwinRank k
    have hm1 : 1 ≤ m := hR.1
    have hL : IsLesserTwinPrime (6 * m - 1) := (a308344_char _).mpr (Or.inr ⟨m, hR, rfl⟩)
    have hc : Nat.count IsLesserTwinPrime (6 * m - 1) = k + 1 := by
      rw [a308344_count m hm1, Nat.count_nth hk]
    rw [← hc, Nat.nth_count hL]
  · push Not at hk
    obtain ⟨hf, hle⟩ := hk
    have hR0 : Nat.nth IsTwinRank k = 0 := Nat.nth_of_card_le hf hle
    have hset : Set.ofPred IsLesserTwinPrime =
        insert 3 (a308344G '' Set.ofPred IsTwinRank) := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image, a308344_char, a308344G]
      constructor
      · rintro (h | ⟨j, hj, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, hj, rfl⟩
      · rintro (h | ⟨j, hj, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, hj, rfl⟩
    have hfL : (Set.ofPred IsLesserTwinPrime).Finite := by
      rw [hset]; exact (hf.image _).insert 3
    have hcard : hfL.toFinset.card = hf.toFinset.card + 1 := by
      have e : hfL.toFinset = insert 3 (hf.toFinset.image a308344G) := by
        ext q
        simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_image, hset,
          Set.mem_insert_iff, Set.mem_image]
      rw [e, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ a308344G_inj]
      simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, a308344G,
        not_exists, not_and]
      intro j hj
      have := hj.1
      omega
    rw [hR0, Nat.nth_of_card_le hfL (by omega)]

theorem a308344_arith (m : ℕ) : ((6 * m - 1) ^ 2 - 1) / 24 = A000326 m := by
  unfold A000326
  rcases m with _ | t
  · simp
  · have e1 : 6 * (t + 1) - 1 = 6 * t + 5 := by omega
    have e2 : 3 * (t + 1) - 1 = 3 * t + 2 := by omega
    rw [e1, e2]
    have e3 : (6 * t + 5) ^ 2 = 12 * ((t + 1) * (3 * t + 2)) + 1 := by ring
    rw [e3, Nat.add_sub_cancel, show (24 : ℕ) = 12 * 2 by norm_num,
      Nat.mul_div_mul_left _ _ (by norm_num)]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a308344.main := by
  intro n hn
  unfold OMA.S_oeis_a308344.A001359 OMA.S_oeis_a308344.A002822
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [OMA.Helpers.a308344_nth k, OMA.Helpers.a308344_arith]
