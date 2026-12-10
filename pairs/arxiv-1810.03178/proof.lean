import OMAStatements.S_arxiv_1810_03178
import Mathlib

/-!
Proof of the statement for arXiv 1810.03178 (monotonicity of sorting and of the trimmed mean).

Everything is reduced to counting. Sorting is a permutation, so for any property `P` of values,
the number of positions `j` with `P (sorted x j)` equals the number of indices `i` with
`P (x i)`; and in a nondecreasing tuple at least `i + 1` positions are `≤` the value at `i`,
while at most `i` positions are `<` it.
1. If `sorted y i < sorted x i`, then at least `i + 1` indices have `y ≤ sorted y i`, hence
   `x ≤ sorted y i < sorted x i`, but at most `i` positions of `sorted x` lie below `sorted x i`.
2. Positions where the two sorted tuples agree are counted value by value: for a value `v` taken
   by both at some position, those positions lie in `{sorted y ≤ v} \ {sorted x < v}`, whose size
   is `#{y ≤ v} - #{x < v} ≤ #{i : x i = v = y i}`. Summing over `v`, sorting does not increase
   the number of agreements, so it does not decrease the number of strict inequalities.
3. The trimmed mean sums the middle sorted entries, so it is monotone by 1; with three strict
   inequalities, 2 gives three strict sorted positions, and at most two positions (the first
   and the last) lie outside the middle.
-/

namespace OMA.Helpers

open OMA.S_arxiv_1810_03178 Finset

/-- Counting a property along a permutation. -/
theorem card_perm1810 {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Fin n → Prop) [DecidablePred P] :
    (univ.filter (fun j => P (σ j))).card = (univ.filter P).card :=
  Finset.card_equiv σ (by simp)

theorem sorted_mono1810 {n : ℕ} (x : Fin n → ℚ) : Monotone (sorted x) := Tuple.monotone_sort x

/-- Counting a property of values: sorting does not change it. -/
theorem card_sorted1810 {n : ℕ} (x : Fin n → ℚ) (P : ℚ → Prop) [DecidablePred P] :
    (univ.filter (fun j => P (sorted x j))).card = (univ.filter (fun i => P (x i))).card :=
  card_perm1810 (Tuple.sort x) (fun i => P (x i))

/-- At least `i + 1` positions of a monotone tuple are at most its value at `i`. -/
theorem le_count1810 {n : ℕ} (f : Fin n → ℚ) (hf : Monotone f) (i : Fin n) :
    i.val + 1 ≤ (univ.filter (fun j => f j ≤ f i)).card := by
  rw [← Fin.card_Iic]
  exact card_le_card fun j hj => by
    simp only [mem_filter, mem_univ, true_and]
    exact hf (mem_Iic.1 hj)

/-- At most `i` positions of a monotone tuple are strictly below its value at `i`. -/
theorem lt_count1810 {n : ℕ} (f : Fin n → ℚ) (hf : Monotone f) (i : Fin n) :
    (univ.filter (fun j => f j < f i)).card ≤ i.val := by
  rw [← Fin.card_Iio]
  exact card_le_card fun j hj => by
    simp only [mem_filter, mem_univ, true_and] at hj
    rw [mem_Iio]
    by_contra h
    push Not at h
    exact absurd (hf h) (not_le.2 hj)

theorem part1_1810 {n : ℕ} (x y : Fin n → ℚ) (hxy : ∀ i, x i ≤ y i) (i : Fin n) :
    sorted x i ≤ sorted y i := by
  by_contra hlt
  push Not at hlt
  have h1 := le_count1810 (sorted y) (sorted_mono1810 y) i
  rw [card_sorted1810 y (fun v => v ≤ sorted y i)] at h1
  have h2 : (univ.filter (fun k => y k ≤ sorted y i)).card ≤
      (univ.filter (fun k => x k ≤ sorted y i)).card :=
    card_le_card fun k hk => by
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact (hxy k).trans hk
  rw [← card_sorted1810 x (fun v => v ≤ sorted y i)] at h2
  have h3 : (univ.filter (fun j => sorted x j ≤ sorted y i)).card ≤
      (univ.filter (fun j => sorted x j < sorted x i)).card :=
    card_le_card fun j hj => by
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact lt_of_le_of_lt hj hlt
  have h4 := lt_count1810 (sorted x) (sorted_mono1810 x) i
  omega

/-- Per value `v`: positions where both sorted tuples equal `v` are no more than indices where both
tuples equal `v`. -/
theorem fiber1810 {n : ℕ} (x y : Fin n → ℚ) (hxy : ∀ i, x i ≤ y i) (v : ℚ) :
    (univ.filter (fun j => sorted x j = v ∧ sorted y j = v)).card ≤
      (univ.filter (fun i => x i = v ∧ y i = v)).card := by
  by_cases hne : (univ.filter (fun j => sorted x j = v ∧ sorted y j = v)).Nonempty
  · obtain ⟨j0, hj0⟩ := hne
    simp only [mem_filter, mem_univ, true_and] at hj0
    set Ys := univ.filter (fun j => sorted y j ≤ v)
    set Xs := univ.filter (fun j => sorted x j < v)
    have hsub : Xs ⊆ Ys := fun j hj => by
      simp only [Xs, Ys, mem_filter, mem_univ, true_and] at hj ⊢
      have hjl : j < j0 := by
        by_contra h
        push Not at h
        have := sorted_mono1810 x h
        rw [hj0.1] at this
        exact absurd hj this.not_gt
      have := sorted_mono1810 y hjl.le
      rw [hj0.2] at this
      exact this
    have hE : univ.filter (fun j => sorted x j = v ∧ sorted y j = v) ⊆ Ys \ Xs := fun j hj => by
      simp only [Xs, Ys, mem_filter, mem_univ, true_and, mem_sdiff] at hj ⊢
      exact ⟨hj.2.le, fun h => absurd hj.1 h.ne⟩
    have hc1 := card_le_card hE
    rw [card_sdiff_of_subset hsub] at hc1
    have hY : Ys.card = (univ.filter (fun i => y i ≤ v)).card := card_sorted1810 y (fun w => w ≤ v)
    have hX : Xs.card = (univ.filter (fun i => x i < v)).card := card_sorted1810 x (fun w => w < v)
    have hU : univ.filter (fun i => y i ≤ v) ⊆
        univ.filter (fun i => x i < v) ∪ univ.filter (fun i => x i = v ∧ y i = v) := fun i hi => by
      simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
      rcases lt_or_eq_of_le ((hxy i).trans hi) with h | h
      · left; exact h
      · right; exact ⟨h, le_antisymm hi (h ▸ hxy i)⟩
    have hc2 := (card_le_card hU).trans (card_union_le _ _)
    have hXY := card_le_card hsub
    omega
  · rw [not_nonempty_iff_eq_empty.1 hne, card_empty]
    exact Nat.zero_le _

theorem part2_1810 {n : ℕ} (x y : Fin n → ℚ) (hxy : ∀ i, x i ≤ y i) :
    (univ.filter (fun i => x i < y i)).card ≤
      (univ.filter (fun i => sorted x i < sorted y i)).card := by
  set V := univ.image x
  have hEs : (univ.filter (fun j => sorted x j = sorted y j)).card =
      ∑ v ∈ V, (univ.filter (fun j => sorted x j = v ∧ sorted y j = v)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun j => sorted x j) (t := V)]
    · refine sum_congr rfl fun v _ => congrArg card ?_
      ext j; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1 ▸ h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
    · intro j _
      exact mem_image.2 ⟨Tuple.sort x j, mem_univ _, rfl⟩
  have hEx : (univ.filter (fun i => x i = y i)).card =
      ∑ v ∈ V, (univ.filter (fun i => x i = v ∧ y i = v)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun i => x i) (t := V)]
    · refine sum_congr rfl fun v _ => congrArg card ?_
      ext i; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1 ▸ h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
    · intro i _
      exact mem_image.2 ⟨i, mem_univ _, rfl⟩
  have hle : (univ.filter (fun j => sorted x j = sorted y j)).card ≤
      (univ.filter (fun i => x i = y i)).card := by
    rw [hEs, hEx]
    exact sum_le_sum fun v _ => fiber1810 x y hxy v
  have hs1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun j => sorted x j = sorted y j)
  have hs2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => x i = y i)
  have hneg1 : univ.filter (fun j => ¬ sorted x j = sorted y j) =
      univ.filter (fun i => sorted x i < sorted y i) := by
    ext j; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => lt_of_le_of_ne (part1_1810 x y hxy j) h, fun h => h.ne⟩
  have hneg2 : univ.filter (fun i => ¬ x i = y i) = univ.filter (fun i => x i < y i) := by
    ext i; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => lt_of_le_of_ne (hxy i) h, fun h => h.ne⟩
  rw [hneg1] at hs1
  rw [hneg2] at hs2
  omega

/-- Positions outside the middle range: at most the first and the last. -/
theorem ends_card1810 {n : ℕ} (hn : 2 ≤ n) :
    (univ.filter (fun i : Fin n => ¬ (0 < i.val ∧ i.val + 1 < n))).card ≤ 2 := by
  have hsub : univ.filter (fun i : Fin n => ¬ (0 < i.val ∧ i.val + 1 < n)) ⊆
      {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := fun i hi => by
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hi ⊢
    rcases Nat.eq_zero_or_pos i.val with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext (show i.val = n - 1 by have := i.isLt; omega)
  exact (card_le_card hsub).trans (card_insert_le _ _)

theorem part3_1810 {n : ℕ} (x y : Fin n → ℚ) (hxy : ∀ i, x i ≤ y i) (hn : 5 ≤ n) :
    tA x ≤ tA y ∧ (3 ≤ (univ.filter (fun i => x i < y i)).card → tA x < tA y) := by
  have hpos : (0 : ℚ) < (n : ℚ) - 2 := by
    have : (5 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  set mid := univ.filter (fun i : Fin n => 0 < i.val ∧ i.val + 1 < n)
  have hsum : ∑ i ∈ mid, sorted x i ≤ ∑ i ∈ mid, sorted y i :=
    sum_le_sum fun i _ => part1_1810 x y hxy i
  refine ⟨div_le_div_of_nonneg_right hsum hpos.le, fun h3 => ?_⟩
  have hstrict := le_trans h3 (part2_1810 x y hxy)
  have hex : ∃ i ∈ mid, sorted x i < sorted y i := by
    by_contra hno
    push Not at hno
    have hsub : univ.filter (fun i => sorted x i < sorted y i) ⊆
        univ.filter (fun i : Fin n => ¬ (0 < i.val ∧ i.val + 1 < n)) := fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      intro hm
      have := hno i (by simp only [mid, mem_filter, mem_univ, true_and]; exact hm)
      exact absurd hi (not_lt.2 this)
    have := (card_le_card hsub).trans (ends_card1810 (n := n) (by omega))
    omega
  obtain ⟨i, hi, hlt⟩ := hex
  have hslt : ∑ i ∈ mid, sorted x i < ∑ i ∈ mid, sorted y i :=
    sum_lt_sum (fun j _ => part1_1810 x y hxy j) ⟨i, hi, hlt⟩
  exact div_lt_div_of_pos_right hslt hpos

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_03178.main := fun _ x y hxy =>
  ⟨OMA.Helpers.part1_1810 x y hxy, OMA.Helpers.part2_1810 x y hxy,
    fun hn => OMA.Helpers.part3_1810 x y hxy hn⟩
