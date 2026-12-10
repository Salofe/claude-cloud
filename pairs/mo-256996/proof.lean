import OMAStatements.S_mo_256996
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_256996

def m256P (e : Nat → Int) (d k : Nat) : Int :=
  ∑ i ∈ Finset.range k, e i * e (i + d)

theorem m256_scan (e : Nat → Int) (d : Nat) : ∀ k, ∃ lo hi : Int,
    scan e d k = (m256P e d k, lo, hi) ∧ (∀ t ≤ k, lo ≤ m256P e d t ∧ m256P e d t ≤ hi) ∧
    (∃ a ≤ k, lo = m256P e d a) ∧ (∃ b ≤ k, hi = m256P e d b) := by
  intro k
  induction k with
  | zero => exact ⟨0, 0, rfl, fun t ht => by
      have : t = 0 := by omega
      subst this; simp [m256P], ⟨0, le_rfl, by simp [m256P]⟩, ⟨0, le_rfl, by simp [m256P]⟩⟩
  | succ k ih =>
    obtain ⟨lo, hi, heq, hb, ⟨a, ha, hla⟩, ⟨b, hbk, hhb⟩⟩ := ih
    have hP : m256P e d (k + 1) = m256P e d k + e k * e (k + d) := by
      simp [m256P, Finset.sum_range_succ]
    refine ⟨min lo (m256P e d (k + 1)), max hi (m256P e d (k + 1)), ?_, ?_, ?_, ?_⟩
    · simp only [scan, heq, hP]
    · intro t ht
      rcases Nat.lt_or_ge t (k + 1) with h | h
      · have := hb t (by omega)
        constructor
        · exact le_trans (min_le_left _ _) this.1
        · exact le_trans this.2 (le_max_left _ _)
      · have : t = k + 1 := by omega
        subst this
        exact ⟨min_le_right _ _, le_max_right _ _⟩
    · rcases le_total lo (m256P e d (k + 1)) with h | h
      · exact ⟨a, by omega, by rw [min_eq_left h, hla]⟩
      · exact ⟨k + 1, le_rfl, min_eq_right h⟩
    · rcases le_total hi (m256P e d (k + 1)) with h | h
      · exact ⟨k + 1, le_rfl, max_eq_right h⟩
      · exact ⟨b, by omega, by rw [max_eq_left h, hhb]⟩

theorem m256_window (e : Nat → Int) (d1 d m : Nat) :
    (Finset.range m).sum (fun i => e (i + d1) * e (i + (d1 + d))) =
      m256P e d (d1 + m) - m256P e d d1 := by
  simp only [m256P]
  rw [Finset.sum_range_add]
  have : ∀ i, e (d1 + i) * e (d1 + i + d) = e (i + d1) * e (i + (d1 + d)) := by
    intro i
    rw [Nat.add_comm d1 i, Nat.add_assoc]
  simp only [this]
  ring

end OMA.Helpers

open OMA.S_mo_256996 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_256996.main := by
  intro N e
  apply le_antisymm
  · -- brute ≤ fast
    unfold brute
    apply Finset.sup_le
    intro d2 hd2
    apply Finset.sup_le
    intro d1 hd1
    apply Finset.sup_le
    intro m hm
    rw [Finset.mem_range] at hd2 hd1 hm
    obtain ⟨lo, hi, heq, hb, -, -⟩ := m256_scan e (d2 - d1) (N - (d2 - d1))
    have hw := m256_window e d1 (d2 - d1) m
    rw [show d1 + (d2 - d1) = d2 by omega] at hw
    rw [hw]
    have h1 := hb (d1 + m) (by omega)
    have h2 := hb d1 (by omega)
    have hj : d2 - d1 - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup (f := fun j => (let d := j + 1;
      let (_, lo, hi) := scan e d (N - d); (hi - lo).toNat)) hj)
    simp only
    rw [show d2 - d1 - 1 + 1 = d2 - d1 by omega, heq]
    simp only
    omega
  · -- fast ≤ brute
    unfold fast
    apply Finset.sup_le
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨lo, hi, heq, hb, ⟨a, ha, hla⟩, ⟨b, hbk, hhb⟩⟩ := m256_scan e (j + 1) (N - (j + 1))
    simp only
    rw [heq]
    simp only
    by_cases h0 : hi - lo = 0
    · rw [h0]; simp
    have hab : a ≠ b := by
      rintro rfl
      exact h0 (by rw [hla, hhb]; ring)
    -- choose the window between min(a,b) and max(a,b)
    set d1 := min a b
    set m := max a b - min a b
    have hd1 : d1 < N - (j + 1) := by
      simp only [d1]; omega
    have key : (hi - lo).toNat =
        ((Finset.range m).sum (fun i => e (i + d1) * e (i + (d1 + (j + 1))))).natAbs := by
      rw [m256_window, show d1 + m = max a b by simp only [d1, m]; omega]
      rcases le_total a b with h | h
      · rw [max_eq_right h, show d1 = a by simp only [d1]; exact min_eq_left h, ← hla, ← hhb]
        have hlh : lo ≤ hi := le_trans (hb 0 (by omega)).1 (hb 0 (by omega)).2
        omega
      · rw [max_eq_left h, show d1 = b by simp only [d1]; exact min_eq_right h, ← hla, ← hhb]
        have hlh : lo ≤ hi := le_trans (hb 0 (by omega)).1 (hb 0 (by omega)).2
        omega
    rw [key]
    unfold brute
    have hd2 : d1 + (j + 1) ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup (f := fun d2 => (Finset.range d2).sup (fun d1 =>
      (Finset.range (N - d2 + 1)).sup (fun m =>
        ((Finset.range m).sum (fun i => e (i + d1) * e (i + d2))).natAbs))) hd2)
    have hd1' : d1 ∈ Finset.range (d1 + (j + 1)) := Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup (f := fun d1' => (Finset.range (N - (d1 + (j + 1)) + 1)).sup
      (fun m => ((Finset.range m).sum (fun i => e (i + d1') * e (i + (d1 + (j + 1))))).natAbs)) hd1')
    have hm : m ∈ Finset.range (N - (d1 + (j + 1)) + 1) := Finset.mem_range.mpr (by
      simp only [m, d1]; omega)
    exact Finset.le_sup (f := fun m => ((Finset.range m).sum
      (fun i => e (i + d1) * e (i + (d1 + (j + 1))))).natAbs) hm
