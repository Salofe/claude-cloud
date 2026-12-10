import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3
import Mathlib

/-!
# Step H1 of the reduction Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R3

Cut the interval from 1 to q * M into q consecutive blocks of length M. The part of a
k-AP-free set lying in a block, shifted down to the interval from 1 to M, is again k-AP-free,
so it has at most r k M elements. Induction on the number of blocks gives the bound.
-/

namespace OMA.Helpers

open Erdos142

theorem e142blk_free_mono {k : ℕ} {S T : Finset ℕ} (hS : (S : Set ℕ).IsAPOfLengthFree k)
    (hTS : T ⊆ S) : (T : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hap
  exact hS t (ht.trans (by exact_mod_cast hTS)) hap

theorem e142blk_free_shift {k : ℕ} {S T : Finset ℕ} (hS : (S : Set ℕ).IsAPOfLengthFree k)
    (c : ℕ) (hT : ∀ x ∈ T, x + c ∈ S) : (T : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hap
  obtain ⟨a, d, hcard, heq⟩ := hap
  have hinj : Function.Injective (fun x : ℕ => x + c) := fun x y h => by simpa using h
  apply hS ((fun x : ℕ => x + c) '' t)
  · rintro y ⟨x, hx, rfl⟩
    exact hT x (ht hx)
  · refine ⟨a + c, d, ?_, ?_⟩
    · rw [← hcard]
      exact (ENat.card_congr (Equiv.Set.image (fun x : ℕ => x + c) t hinj)).symm
    · rw [heq]
      ext y
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨x, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by ring⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a + n • d, ⟨n, hn, rfl⟩, by ring⟩

theorem e142blk_le_r {k M : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 M)
    (hfree : (T : Set ℕ).IsAPOfLengthFree k) : T.card ≤ r k M := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ⟨M, ?_⟩ ⟨T, hT, hfree, rfl⟩
  rintro x ⟨U, hU, _, rfl⟩
  exact (Finset.card_le_card hU).trans (by simp)

theorem e142blk_card (k M : ℕ) : ∀ q : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (q * M) →
    (S : Set ℕ).IsAPOfLengthFree k → S.card ≤ q * r k M := by
  intro q
  induction q with
  | zero =>
    intro S hS _
    have : S = ∅ := by
      apply Finset.subset_empty.mp
      intro x hx
      have := Finset.mem_Icc.mp (hS hx)
      omega
    simp [this]
  | succ q ih =>
    intro S hS hfree
    have hsplit : S.card = (S.filter (fun x => x ≤ q * M)).card +
        (S.filter (fun x => ¬ x ≤ q * M)).card :=
      (Finset.card_filter_add_card_filter_not (fun x => x ≤ q * M)).symm
    have h1 : (S.filter (fun x => x ≤ q * M)).card ≤ q * r k M := by
      apply ih
      · intro x hx
        rw [Finset.mem_filter] at hx
        have := Finset.mem_Icc.mp (hS hx.1)
        exact Finset.mem_Icc.mpr ⟨this.1, hx.2⟩
      · exact e142blk_free_mono hfree (Finset.filter_subset _ _)
    have h2 : (S.filter (fun x => ¬ x ≤ q * M)).card ≤ r k M := by
      set U := S.filter (fun x => ¬ x ≤ q * M) with hU
      have hinj : Set.InjOn (fun x => x - q * M) (U : Set ℕ) := by
        intro x hx y hy hxy
        simp only [hU, Finset.coe_filter, Set.mem_setOf_eq] at hx hy
        simp only at hxy
        omega
      rw [← Finset.card_image_of_injOn hinj]
      apply e142blk_le_r
      · intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        rw [hU, Finset.mem_filter] at hx
        have := Finset.mem_Icc.mp (hS hx.1)
        rw [Finset.mem_Icc]
        constructor
        · omega
        · have e : (q + 1) * M = q * M + M := by ring
          omega
      · apply e142blk_free_shift hfree (q * M)
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        rw [hU, Finset.mem_filter] at hx
        have e : x - q * M + q * M = x := by omega
        rw [e]
        exact hx.1
    rw [hsplit, add_mul, one_mul]
    omega

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3.H1 := by
  intro k q M N _ hN
  show Set.IsAPOfLengthFree.maxCard k N ≤ q * Erdos142.r k M
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro x ⟨S, hS, hfree, rfl⟩
  exact e142blk_card k M q S (hS.trans (Finset.Icc_subset_Icc le_rfl hN)) hfree
