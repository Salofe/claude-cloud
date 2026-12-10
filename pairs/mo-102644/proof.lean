import OMAStatements.S_mo_102644
import Mathlib

/-! The reflections are involutions and compose to the translation by 2. For the orbit claim, write
`x = 2k + r` with `r ∈ [0, 2)` (`k = ⌊x/2⌋`); the representative in `[0, 1]` is `r` if `r ≤ 1` and `2 - r`
otherwise. Uniqueness: two representatives `y, y'` in `[0, 1]` satisfy `y = ±y' + 2m`, which forces `y = y'`. -/

open OMA.S_mo_102644 in
theorem OMA.solution : type_of% @OMA.S_mo_102644.main := by
  refine ⟨fun x => by simp [reflectZero], fun x => by simp [reflectOne], fun x => by
    simp [reflectOne, reflectZero]; ring, ?_⟩
  intro x
  set k : ℤ := ⌊x / 2⌋ with hk
  have h1 : (k : ℝ) ≤ x / 2 := Int.floor_le _
  have h2 : x / 2 < k + 1 := Int.lt_floor_add_one _
  have key : ∀ y y' : ℝ, (0 ≤ y ∧ y ≤ 1) → (0 ≤ y' ∧ y' ≤ 1) → orbit x y → orbit x y' → y = y' := by
    rintro y y' ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨m, hm⟩ ⟨m', hm'⟩
    rcases hm with hm | hm <;> rcases hm' with hm' | hm'
    · have e : (y - y') = 2 * ((m' : ℝ) - m) := by linarith
      have : m' = m := by
        have l1 : ((m' : ℝ) - m) < 1 := by linarith
        have l2 : -1 < ((m' : ℝ) - m) := by linarith
        have l1' : m' - m < 1 := by exact_mod_cast l1
        have l2' : -1 < m' - m := by exact_mod_cast l2
        omega
      subst this
      linarith
    · have e : y + y' = 2 * ((m' : ℝ) - m) := by linarith
      rcases lt_trichotomy (m' - m) 0 with h | h | h
      · have : ((m' - m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show m' - m ≤ -1 by omega)
        push_cast at this
        linarith
      · have : ((m' : ℝ) - m) = 0 := by exact_mod_cast h
        linarith
      · have : (1 : ℝ) ≤ ((m' - m : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ m' - m by omega)
        push_cast at this
        have hy : y = 1 := by linarith
        have hy' : y' = 1 := by linarith
        rw [hy, hy']
    · have e : y + y' = 2 * ((m : ℝ) - m') := by linarith
      rcases lt_trichotomy (m - m') 0 with h | h | h
      · have : ((m - m' : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show m - m' ≤ -1 by omega)
        push_cast at this
        linarith
      · have : ((m : ℝ) - m') = 0 := by exact_mod_cast h
        linarith
      · have : (1 : ℝ) ≤ ((m - m' : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ m - m' by omega)
        push_cast at this
        have hy : y = 1 := by linarith
        have hy' : y' = 1 := by linarith
        rw [hy, hy']
    · have e : (y' - y) = 2 * ((m' : ℝ) - m) := by linarith
      have : m' = m := by
        have l1 : ((m' : ℝ) - m) < 1 := by linarith
        have l2 : -1 < ((m' : ℝ) - m) := by linarith
        have l1' : m' - m < 1 := by exact_mod_cast l1
        have l2' : -1 < m' - m := by exact_mod_cast l2
        omega
      subst this
      linarith
  by_cases hr : x - 2 * k ≤ 1
  · refine ⟨x - 2 * k, ⟨⟨by linarith, hr⟩, k, Or.inl (by ring)⟩, ?_⟩
    rintro y ⟨hy, ho⟩
    exact key y _ hy ⟨by linarith, hr⟩ ho ⟨k, Or.inl (by ring)⟩
  · push_neg at hr
    refine ⟨2 - (x - 2 * k), ⟨⟨by linarith, by linarith⟩, k + 1, Or.inr (by push_cast; ring)⟩, ?_⟩
    rintro y ⟨hy, ho⟩
    exact key y _ hy ⟨by linarith, by linarith⟩ ho ⟨k + 1, Or.inr (by push_cast; ring)⟩
