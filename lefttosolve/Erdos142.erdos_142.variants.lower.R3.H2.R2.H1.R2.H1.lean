import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R2
import Mathlib

/-!
# Step H1 of the reduction Erdos142.erdos_142.variants.lower.R3.H2.R2.H1.R2

Take E to be the image of S under the cast into ZMod p. Since every element of S is at most N
and N < p, the cast is injective on S, so E has the same size. If E contained a nontrivial
4-term progression in ZMod p, pick preimages x0, x1, x2, x3 in S. The congruences
x0 + x2 = 2 x1 and x1 + x3 = 2 x2 hold mod p between natural numbers below 2N + 1 <= p, so they
hold exactly. The difference is nonzero, so x0 differs from x1, and either x0, x1, x2, x3 or
x3, x2, x1, x0 is a progression in S with positive difference, which is excluded.
-/

namespace OMA.Helpers

theorem e142cyc_nat_eq_of_cast {p x y : ℕ} (hx : x < p) (hy : y < p)
    (h : ((x : ℕ) : ZMod p) = ((y : ℕ) : ZMod p)) : x = y := by
  have := (ZMod.natCast_eq_natCast_iff' x y p).mp h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

theorem e142cyc_embed : ∀ N p : ℕ, 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S) →
      ∃ E : Finset (ZMod p), E.card = S.card ∧
        ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E := by
  intro N p hNp S hS hfree
  have hle : ∀ x ∈ S, x ≤ N := fun x hx => (Finset.mem_Icc.mp (hS hx)).2
  refine ⟨S.image (fun x : ℕ => (x : ZMod p)), ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact e142cyc_nat_eq_of_cast (by have := hle x hx; omega) (by have := hle y hy; omega) hxy
  · rintro ⟨a, d, hd, h⟩
    obtain ⟨x0, hx0S, hx0⟩ := Finset.mem_image.mp (h 0 (by norm_num))
    obtain ⟨x1, hx1S, hx1⟩ := Finset.mem_image.mp (h 1 (by norm_num))
    obtain ⟨x2, hx2S, hx2⟩ := Finset.mem_image.mp (h 2 (by norm_num))
    obtain ⟨x3, hx3S, hx3⟩ := Finset.mem_image.mp (h 3 (by norm_num))
    have b0 := hle x0 hx0S
    have b1 := hle x1 hx1S
    have b2 := hle x2 hx2S
    have b3 := hle x3 hx3S
    have e1 : x0 + x2 = 2 * x1 := by
      apply e142cyc_nat_eq_of_cast (p := p) (by omega) (by omega)
      push_cast
      rw [hx0, hx1, hx2]
      push_cast
      ring
    have e2 : x1 + x3 = 2 * x2 := by
      apply e142cyc_nat_eq_of_cast (p := p) (by omega) (by omega)
      push_cast
      rw [hx1, hx2, hx3]
      push_cast
      ring
    have hne : x0 ≠ x1 := by
      intro h01
      apply hd
      have : ((x1 : ℕ) : ZMod p) - ((x0 : ℕ) : ZMod p) = d := by
        rw [hx0, hx1]
        push_cast
        ring
      rw [← this, h01, sub_self]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · apply hfree
      refine ⟨x0, x1 - x0, by omega, fun i hi => ?_⟩
      interval_cases i
      · simpa using hx0S
      · have : x0 + 1 * (x1 - x0) = x1 := by omega
        rw [this]; exact hx1S
      · have : x0 + 2 * (x1 - x0) = x2 := by omega
        rw [this]; exact hx2S
      · have : x0 + 3 * (x1 - x0) = x3 := by omega
        rw [this]; exact hx3S
    · apply hfree
      refine ⟨x3, x0 - x1, by omega, fun i hi => ?_⟩
      interval_cases i
      · simpa using hx3S
      · have : x3 + 1 * (x0 - x1) = x2 := by omega
        rw [this]; exact hx2S
      · have : x3 + 2 * (x0 - x1) = x1 := by omega
        rw [this]; exact hx1S
      · have : x3 + 3 * (x0 - x1) = x0 := by omega
        rw [this]; exact hx0S

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R2.H1 :=
  OMA.Helpers.e142cyc_embed
