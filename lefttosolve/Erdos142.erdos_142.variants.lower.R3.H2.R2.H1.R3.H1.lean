import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R3
import Mathlib

/-!
# Step H1 of the reduction Erdos142.erdos_142.variants.lower.R3.H2.R2.H1.R3

Cut [1, q M] into q consecutive blocks of length M. The part of a set without 4-term
progressions lying in block j, shifted down by j M, is a subset of [1, M], and it has no 4-term
progression either: shifting such a progression back up would give one inside the set. So
each block part has at most r 4 M elements and the whole set has at most q r 4 M elements.
-/

namespace OMA.Helpers

/-- The preimage of a progression-free set under a shift by a constant is progression-free:
the shifted copy of a progression is a progression of the same length inside the set. -/
theorem e142_shift_preimage_apfree (s : Set ℕ) (l : ℕ∞) (c : ℕ)
    (hs : s.IsAPOfLengthFree l) : ((fun y : ℕ => y + c) ⁻¹' s).IsAPOfLengthFree l := by
  intro t ht hap
  obtain ⟨a, d, hcard, heq⟩ := hap
  apply hs ((fun y : ℕ => y + c) '' t) (Set.image_subset_iff.mpr ht)
  refine ⟨a + c, d, ?_, ?_⟩
  · have hinj : Set.InjOn (fun y : ℕ => y + c) t := fun x _ y _ h => by simpa using h
    exact hinj.encard_image.trans hcard
  · rw [heq]
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, add_right_comm _ _ _⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨a + n • d, ⟨n, hn, rfl⟩, add_right_comm _ _ _⟩

/-- A progression-free subset of [1, M] has at most maxCard k M elements. -/
theorem e142_card_le_maxCard (k M : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 M)
    (hfree : (T : Set ℕ).IsAPOfLengthFree k) :
    T.card ≤ Set.IsAPOfLengthFree.maxCard k M := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨M, ?_⟩
    rintro x ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS
  · exact ⟨T, hT, hfree, rfl⟩

/-- Block decomposition: a progression-free subset of [1, N] with N at most q M has at most
q maxCard k M elements. -/
theorem e142_card_le_blocks (k q M N : ℕ) (hN : N ≤ q * M) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ q * Set.IsAPOfLengthFree.maxCard k M := by
  classical
  let T : ℕ → Finset ℕ := fun j => (Finset.Icc 1 M).filter (fun y => y + j * M ∈ S)
  have hcover : S ⊆ (Finset.range q).biUnion (fun j => (T j).image (fun y => y + j * M)) := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hS hx)
    have hM : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · subst h
        simp at hN
        omega
      · exact h
    have hdm := Nat.div_add_mod' (x - 1) M
    have hmod := Nat.mod_lt (x - 1) hM
    have hj : (x - 1) / M < q := by
      rw [Nat.div_lt_iff_lt_mul hM]
      omega
    generalize (x - 1) / M = j at hdm hj
    generalize (x - 1) % M = y at hdm hmod
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    refine ⟨j, hj, y + 1, ?_, by omega⟩
    simp only [T, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hxe : y + 1 + j * M = x := by omega
    rw [hxe]
    exact hx
  calc S.card ≤ ((Finset.range q).biUnion (fun j => (T j).image (fun y => y + j * M))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ j ∈ Finset.range q, ((T j).image (fun y => y + j * M)).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range q, Set.IsAPOfLengthFree.maxCard k M := by
        apply Finset.sum_le_sum
        intro j _
        refine Finset.card_image_le.trans ?_
        apply e142_card_le_maxCard
        · exact Finset.filter_subset _ _
        · have hsub : ((T j : Finset ℕ) : Set ℕ) ⊆ (fun y : ℕ => y + j * M) ⁻¹' (S : Set ℕ) := by
            intro y hy
            simp only [T, Finset.coe_filter, Set.mem_ofPred_eq] at hy
            simpa using hy.2
          intro t ht hap
          exact e142_shift_preimage_apfree _ _ (j * M) hfree t (ht.trans hsub) hap
    _ = q * Set.IsAPOfLengthFree.maxCard k M := by simp

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R3.H1 := by
  intro q M N hN
  apply csSup_le'
  rintro x ⟨S, hS, hfree, rfl⟩
  exact e142_card_le_blocks 4 q M N hN S hS hfree
