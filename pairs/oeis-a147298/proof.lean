import OMAStatements.S_oeis_a147298

namespace OMA.Helpers

open OMA.S_oeis_a147298

theorem a147298_rad_mul {x y : ℕ} (h : x.Coprime y) : rad (x * y) = rad x * rad y := by
  unfold rad
  rw [Nat.Coprime.primeFactors_mul h, Finset.prod_union h.disjoint_primeFactors]

theorem a147298_rad_one : rad 1 = 1 := by simp [rad]

/-- The value of the split at `m`, without the factor `rad n`. -/
def a147298G (n m : ℕ) : ℕ := rad m * rad (n - m)

theorem a147298_term (n m : ℕ) (hm : m < n) (hc : m.Coprime n) :
    rad (m * (n - m) * n) = rad n * a147298G n m := by
  have h1 : m.Coprime (n - m) := (Nat.coprime_sub_self_right hm.le).mpr hc
  have h2 : (n - m).Coprime n := (Nat.coprime_self_sub_left hm.le).mpr hc
  have h3 : (m * (n - m)).Coprime n := Nat.Coprime.mul_left hc h2
  rw [a147298_rad_mul h3, a147298_rad_mul h1, a147298G]
  ring

theorem a147298_scan_le (n : ℕ) : ∀ k m, 1 ≤ m → m ≤ max k 1 → m.Coprime n →
    scan n k ≤ a147298G n m := by
  intro k
  induction k with
  | zero =>
    intro m h1 h2 _
    have : m = 1 := by omega
    subst this
    simp [scan, a147298G, a147298_rad_one]
  | succ k ih =>
    intro m h1 h2 hc
    simp only [scan]
    by_cases hm : m = k + 1
    · subst hm
      rw [if_pos hc]
      exact min_le_right _ _
    · have hle : scan n k ≤ a147298G n m := ih m h1 (by omega) hc
      split_ifs
      · exact (min_le_left _ _).trans hle
      · exact hle

theorem a147298_scan_attained (n : ℕ) : ∀ k, ∃ m, 1 ≤ m ∧ m ≤ max k 1 ∧ m.Coprime n ∧
    scan n k = a147298G n m := by
  intro k
  induction k with
  | zero => exact ⟨1, le_refl _, by omega, Nat.coprime_one_left n, by
      simp [scan, a147298G, a147298_rad_one]⟩
  | succ k ih =>
    obtain ⟨m, h1, h2, hc, he⟩ := ih
    simp only [scan]
    split_ifs with hk
    · rcases le_total (scan n k) (rad (k + 1) * rad (n - (k + 1))) with hl | hl
      · rw [min_eq_left hl]
        exact ⟨m, h1, by omega, hc, he⟩
      · rw [min_eq_right hl]
        exact ⟨k + 1, by omega, by omega, hk, rfl⟩
    · exact ⟨m, h1, by omega, hc, he⟩

theorem a147298_main (n : ℕ) (hn : 2 ≤ n) : a147298 n hn = rad n * scan n (n / 2) := by
  apply le_antisymm
  · obtain ⟨m, h1, h2, hc, he⟩ := a147298_scan_attained n (n / 2)
    have hm : m < n := by omega
    rw [he, ← a147298_term n m hm hc]
    apply Finset.min'_le
    rw [Finset.mem_image]
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, by omega, hc⟩, rfl⟩
  · unfold a147298
    have hmem := Finset.min'_mem ((splits n).image (fun m => rad (m * (n - m) * n))) (by
      apply Finset.Nonempty.image
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      exact ⟨by omega, Nat.coprime_one_left n⟩)
    obtain ⟨m, hm, he⟩ := Finset.mem_image.mp hmem
    rw [← he]
    obtain ⟨hmr, hm0, hc⟩ := Finset.mem_filter.mp hm
    have hmn : m < n := Finset.mem_range.mp hmr
    rw [a147298_term n m hmn hc]
    apply Nat.mul_le_mul_left
    by_cases hle : m ≤ n / 2
    · exact a147298_scan_le n (n / 2) m hm0 (by omega) hc
    · have hc' : (n - m).Coprime n := (Nat.coprime_self_sub_left hmn.le).mpr hc
      have hg : a147298G n m = a147298G n (n - m) := by
        unfold a147298G
        rw [Nat.sub_sub_self hmn.le, mul_comm]
      rw [hg]
      exact a147298_scan_le n (n / 2) (n - m) (by omega) (by omega) hc'

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a147298.main := by
  intro n hn
  exact OMA.Helpers.a147298_main n hn
