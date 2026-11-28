import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3_H1_R2
import Mathlib

-- Proof of step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R3.H1.R2.H1
-- (Bertrand-prime cyclic transference of 4-AP-freeness).
-- Credit: @Salofe

namespace OMA.Helpers

/-- Two naturals below `q` with equal images in `ZMod q` are equal. -/
lemma e142cyc_eq_of_cast_eq {q u v : ℕ} (hu : u < q) (hv : v < q)
    (h : (u : ZMod q) = (v : ZMod q)) : u = v := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h

/-- Three naturals with `x + z = 2 y` and `x ≠ y`, plus a fourth with `y + w = 2 z`,
form a 4-AP with positive difference, read upwards from `x` or from `w`. -/
lemma e142cyc_four_ap {S : Finset ℕ} {x y z w : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (hw : w ∈ S) (h1 : x + z = 2 * y) (h2 : y + w = 2 * z) (hxy : x ≠ y) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S := by
  rcases Nat.lt_or_gt_of_ne hxy with hlt | hgt
  · refine ⟨x, y - x, by omega, ?_⟩
    intro i hi
    interval_cases i
    · simpa using hx
    · have : x + 1 * (y - x) = y := by omega
      rw [this]; exact hy
    · have : x + 2 * (y - x) = z := by omega
      rw [this]; exact hz
    · have : x + 3 * (y - x) = w := by omega
      rw [this]; exact hw
  · refine ⟨w, x - y, by omega, ?_⟩
    intro i hi
    interval_cases i
    · simpa using hw
    · have : w + 1 * (x - y) = z := by omega
      rw [this]; exact hz
    · have : w + 2 * (x - y) = y := by omega
      rw [this]; exact hy
    · have : w + 3 * (x - y) = x := by omega
      rw [this]; exact hx

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3_H1_R2.H1 := by
  intro N S hN hS hfree
  obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hle : ∀ x ∈ S, x ≤ N := fun x hx => (Finset.mem_Icc.mp (hS hx)).2
  refine ⟨q, hq, hq1, by omega, ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact e142cyc_eq_of_cast_eq (by have := hle x hx; omega) (by have := hle y hy; omega) hxy
  · rintro ⟨a, d, hd, hmem⟩
    have pick : ∀ i : ℕ, i < 4 → ∃ x ∈ S, (x : ZMod q) = a + (i : ZMod q) * d := by
      intro i hi
      exact Finset.mem_image.mp (hmem i hi)
    obtain ⟨x0, hx0, e0⟩ := pick 0 (by norm_num)
    obtain ⟨x1, hx1, e1⟩ := pick 1 (by norm_num)
    obtain ⟨x2, hx2, e2⟩ := pick 2 (by norm_num)
    obtain ⟨x3, hx3, e3⟩ := pick 3 (by norm_num)
    have b0 := hle x0 hx0
    have b1 := hle x1 hx1
    have b2 := hle x2 hx2
    have b3 := hle x3 hx3
    push_cast at e0 e1 e2 e3
    have h1 : x0 + x2 = 2 * x1 := by
      apply e142cyc_eq_of_cast_eq (q := q) (by omega) (by omega)
      push_cast
      rw [e0, e1, e2]
      ring
    have h2 : x1 + x3 = 2 * x2 := by
      apply e142cyc_eq_of_cast_eq (q := q) (by omega) (by omega)
      push_cast
      rw [e1, e2, e3]
      ring
    have hne : x0 ≠ x1 := by
      intro h
      apply hd
      have : (x0 : ZMod q) = (x1 : ZMod q) := by rw [h]
      rw [e0, e1] at this
      linear_combination -this
    exact hfree (e142cyc_four_ap hx0 hx1 hx2 hx3 h1 h2 hne)
