import OMAStatements.S_oeis_a347529
import Mathlib

/-!
Proof idea. Write `T d = d (d + 1) / 2` and `d = 2k - 1`.
* Soundness: every label on the stack `columnSteps n x m` was pushed at its own step, so it
  satisfies `T e + e x ≤ n` and `e ∣ n - T e`.
* Completeness: if `T d + d x ≤ n`, `d ∣ n - T d`, `d` is odd and no later step `m > d` fires
  (`T m + m x > n`), then `d` stays on top of the stack.
Part 2: if `d` occurs in some column then `n = T d + d t`; conversely if `n = T d + d t` take the
column `x = t`, where no later step fires since `T m + m t > T d + d t` for `m > d`.
Part 3 follows from part 2 (consecutive admissible rows differ by `d`). Part 1 is the bijection
`k ↦ 2k - 1`: admissible lengths in `consecutiveLengths` are odd, and
`2 n = d (2 s + d - 1)` is the same as `n = T d + d (s - 1)`.
-/

namespace OMA.Helpers

open OMA.S_oeis_a347529 Finset

theorem a347_tri2 (d : ℕ) : 2 * triangular d = d * (d + 1) := by
  unfold triangular
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd

theorem a347_sound (n x : ℕ) : ∀ m, ∀ e ∈ columnSteps n x m,
    1 ≤ e ∧ e ≤ m ∧ triangular e + e * x ≤ n ∧ e ∣ n - triangular e := by
  intro m
  induction m with
  | zero => intro e he; simp [columnSteps] at he
  | succ m ih =>
    intro e he
    simp only [columnSteps] at he
    split_ifs at he with hc hodd
    · rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨by omega, le_rfl, hc.1, hc.2⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih e he'
        exact ⟨h1, by omega, h3, h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih e (List.mem_of_mem_drop he)
      exact ⟨h1, by omega, h3, h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih e he
      exact ⟨h1, by omega, h3, h4⟩

theorem a347_complete (n x d : ℕ) (hd1 : 1 ≤ d) (hodd : d % 2 = 1)
    (hle : triangular d + d * x ≤ n) (hdvd : d ∣ n - triangular d)
    (hlater : ∀ m, d < m → n < triangular m + m * x) :
    ∀ M, d ≤ M → ∃ rest, columnSteps n x M = d :: rest := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    refine ⟨columnSteps n x d', ?_⟩
    simp only [columnSteps]
    rw [if_pos ⟨hle, hdvd⟩, if_pos hodd]
  | succ M hM ih =>
    obtain ⟨rest, hrest⟩ := ih
    refine ⟨rest, ?_⟩
    simp only [columnSteps]
    have hn := hlater (M + 1) (by omega)
    rw [if_neg (by omega), hrest]

theorem a347_entry_pos (n k : ℕ) :
    0 < entry n k ↔ ∃ x < n, 2 * k - 1 ∈ columnSteps n x n := by
  unfold entry
  rw [Finset.sum_pos_iff]
  constructor
  · rintro ⟨x, hx, hpos⟩
    refine ⟨x, Finset.mem_range.mp hx, ?_⟩
    by_contra h
    simp [h] at hpos
  · rintro ⟨x, hx, hmem⟩
    refine ⟨x, Finset.mem_range.mpr hx, ?_⟩
    simp only [hmem, if_true]
    split_ifs <;> norm_num

theorem a347_part2 (k n : ℕ) (hk : 0 < k) :
    0 < entry n k ↔ ∃ t : ℕ, n = firstRow k + (2 * k - 1) * t := by
  rw [a347_entry_pos]
  set d := 2 * k - 1 with hd
  have hd1 : 1 ≤ d := by omega
  have hodd : d % 2 = 1 := by omega
  have h2 := a347_tri2 d
  have hfr : firstRow k = triangular d := rfl
  rw [hfr]
  constructor
  · rintro ⟨x, -, hmem⟩
    obtain ⟨-, -, hle, hdvd⟩ := a347_sound n x n d hmem
    obtain ⟨t, ht⟩ := hdvd
    exact ⟨t, by omega⟩
  · rintro ⟨t, ht⟩
    have hTd : d ≤ triangular d := by nlinarith
    refine ⟨t, ?_, ?_⟩
    · have : t ≤ d * t := Nat.le_mul_of_pos_left t hd1
      omega
    · have hlater : ∀ m, d < m → n < triangular m + m * t := by
        intro m hm
        have h2m := a347_tri2 m
        have hmt : d * t ≤ m * t := Nat.mul_le_mul_right t hm.le
        have : d * (d + 1) < m * (m + 1) := Nat.mul_lt_mul'' hm (by omega)
        omega
      obtain ⟨rest, hrest⟩ := a347_complete n t d hd1 hodd (by omega)
        ⟨t, by omega⟩ hlater n (by omega)
      rw [hrest]
      exact List.mem_cons_self

end OMA.Helpers

open OMA.Helpers OMA.S_oeis_a347529 in
theorem OMA.solution : type_of% @OMA.S_oeis_a347529.main := by
  refine ⟨?_, fun k n hk => a347_part2 k n hk, ?_⟩
  · intro n hn
    -- bijection k ↦ 2k - 1
    refine Finset.card_nbij' (fun k => 2 * k - 1) (fun d => (d + 1) / 2) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [nonzeroColumns, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hk
      obtain ⟨⟨hk1, hkn⟩, hfr, hpos⟩ := hk
      obtain ⟨t, ht⟩ := (a347_part2 k n (by omega)).mp hpos
      have h2 := a347_tri2 (2 * k - 1)
      have hfr' : firstRow k = triangular (2 * k - 1) := rfl
      rw [hfr'] at ht
      simp only [consecutiveLengths, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq]
      have hTd : 2 * k - 1 ≤ triangular (2 * k - 1) := by nlinarith
      have htn : t + 1 ≤ n := by
        have : t ≤ (2 * k - 1) * t := Nat.le_mul_of_pos_left t (by omega)
        omega
      refine ⟨⟨by omega, by omega⟩, ⟨k + t, ?_⟩, t + 1, ⟨by omega, htn⟩, ?_⟩
      · -- n = (2k-1) (k + t)
        have e : 2 * k - 1 + 1 = 2 * k := by omega
        rw [e] at h2
        have : 2 * n = 2 * ((2 * k - 1) * (k + t)) := by
          rw [ht, Nat.mul_add, Nat.mul_add, h2]
          have : (2 * k - 1) * (2 * k) = 2 * ((2 * k - 1) * k) := by ring
          rw [this]; ring
        omega
      · have e : 2 * k - 1 + 1 = 2 * k := by omega
        rw [e] at h2
        rw [ht, Nat.mul_add, h2]
        have : 2 * (t + 1) + (2 * k - 1) - 1 = 2 * t + 2 * k := by omega
        rw [this]; ring
    · intro d hd
      simp only [consecutiveLengths, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hd
      obtain ⟨⟨hd1, hdn⟩, hdvd, s, ⟨hs1, hsn⟩, hs⟩ := hd
      -- d is odd
      have hodd : d % 2 = 1 := by
        by_contra hev
        have hev' : d % 2 = 0 := by omega
        obtain ⟨c, hc⟩ := hdvd
        obtain ⟨e, he⟩ : ∃ e, d = 2 * e := ⟨d / 2, by omega⟩
        rw [hc, he] at hs
        have : 2 * (2 * e * c) = 2 * e * (2 * s + 2 * e - 1) := hs
        have hepos : 0 < e := by omega
        have : 2 * c = 2 * s + 2 * e - 1 := by
          have h4 : 2 * e * (2 * c) = 2 * e * (2 * s + 2 * e - 1) := by rw [← this]; ring
          exact Nat.eq_of_mul_eq_mul_left (by omega) h4
        omega
      set k := (d + 1) / 2 with hkdef
      have hdk : 2 * k - 1 = d := by omega
      simp only [nonzeroColumns, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq]
      have h2 := a347_tri2 d
      have hn_eq : n = firstRow k + (2 * k - 1) * (s - 1) := by
        have hfr' : firstRow k = triangular (2 * k - 1) := rfl
        rw [hfr', hdk]
        have hsd : 2 * s + d - 1 = 2 * (s - 1) + (d + 1) := by omega
        rw [hsd] at hs
        have : 2 * n = 2 * (triangular d + d * (s - 1)) := by
          rw [hs, Nat.mul_add 2 (triangular d), h2]; ring
        omega
      refine ⟨⟨by omega, by omega⟩, ?_, (a347_part2 k n (by omega)).mpr ⟨s - 1, hn_eq⟩⟩
      rw [hn_eq]; exact Nat.le_add_right _ _
    · intro k hk
      simp only [nonzeroColumns, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hk
      show (2 * k - 1 + 1) / 2 = k
      omega
    · intro d hd
      simp only [consecutiveLengths, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hd
      obtain ⟨⟨hd1, hdn⟩, hdvd, s, ⟨hs1, hsn⟩, hs⟩ := hd
      have hodd : d % 2 = 1 := by
        by_contra hev
        obtain ⟨c, hc⟩ := hdvd
        obtain ⟨e, he⟩ : ∃ e, d = 2 * e := ⟨d / 2, by omega⟩
        rw [hc, he] at hs
        have hepos : 0 < e := by omega
        have : 2 * c = 2 * s + 2 * e - 1 := by
          have h4 : 2 * e * (2 * c) = 2 * e * (2 * s + 2 * e - 1) := by rw [← hs]; ring
          exact Nat.eq_of_mul_eq_mul_left (by omega) h4
        omega
      show 2 * ((d + 1) / 2) - 1 = d
      omega
  · intro k i j hk hij hi hj hzero
    obtain ⟨t1, ht1⟩ := (a347_part2 k i hk).mp hi
    obtain ⟨t2, ht2⟩ := (a347_part2 k j hk).mp hj
    have hd1 : 1 ≤ 2 * k - 1 := by omega
    have hlt : t1 < t2 := by
      by_contra h
      have : (2 * k - 1) * t2 ≤ (2 * k - 1) * t1 := Nat.mul_le_mul_left _ (by omega)
      omega
    by_cases hc : t2 = t1 + 1
    · subst hc
      rw [ht1, ht2, Nat.mul_add]; omega
    · exfalso
      have hm := hzero (firstRow k + (2 * k - 1) * (t1 + 1))
        (by
          rw [Finset.mem_Ioo]
          have h3 : (2 * k - 1) * (t1 + 1) + (2 * k - 1) ≤ (2 * k - 1) * t2 := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_add] at h3 ⊢
          omega)
      have := (a347_part2 k _ hk).mpr ⟨t1 + 1, rfl⟩
      omega
