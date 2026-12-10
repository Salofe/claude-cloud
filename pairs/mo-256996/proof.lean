import OMAStatements.S_mo_256996
import Mathlib


namespace OMA.Helpers.Mo256996
open OMA.S_mo_256996

/-- Prefix sums of the lag-`d` autocorrelation. -/
def P (e : ℕ → ℤ) (d k : ℕ) : ℤ := ∑ i ∈ Finset.range k, e i * e (i + d)

theorem scan_fst (e : ℕ → ℤ) (d k : ℕ) : (scan e d k).1 = P e d k := by
  induction k with
  | zero => simp [scan, P]
  | succ k ih =>
    show (scan e d k).1 + e k * e (k + d) = P e d (k + 1)
    rw [ih]
    simp [P, Finset.sum_range_succ]

theorem scan_bounds (e : ℕ → ℤ) (d k : ℕ) :
    (∀ j, j ≤ k → (scan e d k).2.1 ≤ P e d j ∧ P e d j ≤ (scan e d k).2.2) ∧
    (∃ x, x ≤ k ∧ (scan e d k).2.2 = P e d x) ∧
    (∃ y, y ≤ k ∧ (scan e d k).2.1 = P e d y) := by
  induction k with
  | zero =>
    refine ⟨fun j hj => ?_, ⟨0, le_refl _, ?_⟩, ⟨0, le_refl _, ?_⟩⟩
    · have : j = 0 := by omega
      subst this; simp [scan, P]
    · simp [scan, P]
    · simp [scan, P]
  | succ k ih =>
    obtain ⟨hb, ⟨x, hx, hxe⟩, ⟨y, hy, hye⟩⟩ := ih
    have hs : scan e d (k + 1) =
        ((scan e d k).1 + e k * e (k + d),
          min (scan e d k).2.1 ((scan e d k).1 + e k * e (k + d)),
          max (scan e d k).2.2 ((scan e d k).1 + e k * e (k + d))) := rfl
    have hP : P e d (k + 1) = (scan e d k).1 + e k * e (k + d) := by
      rw [scan_fst]; simp [P, Finset.sum_range_succ]
    rw [hs]
    simp only
    rw [← hP]
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · rcases Nat.lt_or_ge j (k + 1) with h | h
      · have := hb j (by omega)
        exact ⟨le_trans (min_le_left _ _) this.1, le_trans this.2 (le_max_left _ _)⟩
      · have : j = k + 1 := by omega
        subst this
        exact ⟨min_le_right _ _, le_max_right _ _⟩
    · rcases le_total (scan e d k).2.2 (P e d (k + 1)) with h | h
      · exact ⟨k + 1, le_refl _, max_eq_right h⟩
      · exact ⟨x, by omega, by rw [max_eq_left h, hxe]⟩
    · rcases le_total (scan e d k).2.1 (P e d (k + 1)) with h | h
      · exact ⟨y, by omega, by rw [min_eq_left h, hye]⟩
      · exact ⟨k + 1, le_refl _, min_eq_right h⟩

theorem window (e : ℕ → ℤ) (a d m : ℕ) :
    ∑ i ∈ Finset.range m, e (i + a) * e (i + (a + d)) = P e d (a + m) - P e d a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show a + (m + 1) = a + m + 1 by omega]
    simp only [P, Finset.sum_range_succ]
    rw [show m + (a + d) = a + m + d by omega, show m + a = a + m by omega]
    ring

theorem fast_term (e : ℕ → ℤ) (d n : ℕ) :
    (match scan e d n with | (_, lo, hi) => (hi - lo).toNat) =
      ((scan e d n).2.2 - (scan e d n).2.1).toNat := by
  rcases scan e d n with ⟨a, b, c⟩
  rfl

end OMA.Helpers.Mo256996

open OMA.Helpers.Mo256996 in
open OMA.S_mo_256996 in
theorem OMA.solution : type_of% @OMA.S_mo_256996.main := by
  intro N e
  unfold OMA.S_mo_256996.brute OMA.S_mo_256996.fast
  apply le_antisymm
  · apply Finset.sup_le
    intro d2 hd2
    rw [Finset.mem_range] at hd2
    apply Finset.sup_le
    intro d1 hd1
    rw [Finset.mem_range] at hd1
    apply Finset.sup_le
    intro m hm
    rw [Finset.mem_range] at hm
    have hw := window e d1 (d2 - d1) m
    rw [show d1 + (d2 - d1) = d2 by omega] at hw
    rw [hw]
    have hj : d2 - d1 - 1 ∈ Finset.range N := by rw [Finset.mem_range]; omega
    refine le_trans ?_ (Finset.le_sup (f := fun j =>
      match scan e (j + 1) (N - (j + 1)) with | (_, lo, hi) => (hi - lo).toNat) hj)
    simp only
    try rw [fast_term]
    rw [show d2 - d1 - 1 + 1 = d2 - d1 by omega]
    obtain ⟨hb, -, -⟩ := scan_bounds e (d2 - d1) (N - (d2 - d1))
    have h1 := hb (d1 + m) (by omega)
    have h2 := hb d1 (by omega)
    have key : ((P e (d2 - d1) (d1 + m) - P e (d2 - d1) d1).natAbs : ℤ) ≤
        (scan e (d2 - d1) (N - (d2 - d1))).2.2 - (scan e (d2 - d1) (N - (d2 - d1))).2.1 := by
      rw [Int.natCast_natAbs]
      exact abs_sub_le_iff.mpr ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
    generalize (P e (d2 - d1) (d1 + m) - P e (d2 - d1) d1).natAbs = t at key ⊢
    exact (Int.le_toNat (le_trans (Int.natCast_nonneg t) key)).mpr key
  · apply Finset.sup_le
    intro j hj
    rw [Finset.mem_range] at hj
    try simp only
    try rw [fast_term]
    obtain ⟨hb, ⟨x, hx, hxe⟩, ⟨y, hy, hye⟩⟩ := scan_bounds e (j + 1) (N - (j + 1))
    set hi := (scan e (j + 1) (N - (j + 1))).2.2
    set lo := (scan e (j + 1) (N - (j + 1))).2.1
    rcases le_or_gt (hi - lo) 0 with h0 | h0
    · have : (hi - lo).toNat = 0 := by omega
      rw [this]; exact Nat.zero_le _
    · set a := min x y
      set b := max x y
      have hab : a < N - (j + 1) := by
        by_contra hc
        have : x = y := by omega
        subst this
        omega
      have hd2 : a + (j + 1) ∈ Finset.range N := by rw [Finset.mem_range]; omega
      have hd1 : a ∈ Finset.range (a + (j + 1)) := by rw [Finset.mem_range]; omega
      have hm : b - a ∈ Finset.range (N - (a + (j + 1)) + 1) := by
        rw [Finset.mem_range]; omega
      refine le_trans ?_ (Finset.le_sup (f := fun d2 => (Finset.range d2).sup fun d1 =>
        (Finset.range (N - d2 + 1)).sup fun m =>
          (∑ i ∈ Finset.range m, e (i + d1) * e (i + d2)).natAbs) hd2)
      refine le_trans ?_ (Finset.le_sup (f := fun d1 =>
        (Finset.range (N - (a + (j + 1)) + 1)).sup fun m =>
          (∑ i ∈ Finset.range m, e (i + d1) * e (i + (a + (j + 1)))).natAbs) hd1)
      refine le_trans ?_ (Finset.le_sup (f := fun m =>
          (∑ i ∈ Finset.range m, e (i + a) * e (i + (a + (j + 1)))).natAbs) hm)
      try simp only
      rw [window, show a + (b - a) = b by omega]
      rcases le_total x y with hxy | hxy
      · have ha : a = x := min_eq_left hxy
        have hb' : b = y := max_eq_right hxy
        rw [ha, hb', hxe, hye]
        omega
      · have ha : a = y := min_eq_right hxy
        have hb' : b = x := max_eq_left hxy
        rw [ha, hb', hxe, hye]
        omega
