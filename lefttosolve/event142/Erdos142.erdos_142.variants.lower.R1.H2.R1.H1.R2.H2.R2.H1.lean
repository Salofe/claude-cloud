import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R2
import Mathlib

/-!
Step H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R2: composition of
progressions. The `i`-th term of the inner progression is an index `j = a₂ + (i-1) q₂ ∈ [1, M]`;
since `j ≥ 1` (indeed `a₂ ≥ 1` as soon as there is a first term), the outer term at index `j` is
`a + (j-1) q = a + (a₂ - 1) q + (i-1) q q₂`. This gives membership in `[1, N]`, and the two filters
select exactly the same indices `i`, so their sizes agree.
-/

namespace OMA.Helpers

/-- Index arithmetic for composed progressions. -/
lemma e142comp_index (a q a₂ q₂ i : ℕ) (ha : 1 ≤ a₂) :
    a + (a₂ + (i - 1) * q₂ - 1) * q = a + (a₂ - 1) * q + (i - 1) * (q * q₂) := by
  have h : a₂ + (i - 1) * q₂ - 1 = (a₂ - 1) + (i - 1) * q₂ := by omega
  rw [h]
  ring

/-- The first index of a nonempty inner progression is at least `1`. -/
lemma e142comp_first {M a₂ q₂ M₂ : ℕ}
    (hin₂ : ∀ i ∈ Finset.Icc 1 M₂, a₂ + (i - 1) * q₂ ∈ Finset.Icc 1 M) (hM₂ : 1 ≤ M₂) :
    1 ≤ a₂ := by
  have h := hin₂ 1 (Finset.mem_Icc.mpr ⟨le_refl 1, hM₂⟩)
  simpa using (Finset.mem_Icc.mp h).1

/-- Each composed term is an outer term at an index in `[1, M]`. -/
lemma e142comp_term {N : ℕ} {a q M a₂ q₂ M₂ : ℕ}
    (hin : ∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N)
    (hin₂ : ∀ i ∈ Finset.Icc 1 M₂, a₂ + (i - 1) * q₂ ∈ Finset.Icc 1 M)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 M₂) :
    a + (a₂ - 1) * q + (i - 1) * (q * q₂) = a + (a₂ + (i - 1) * q₂ - 1) * q ∧
      a + (a₂ - 1) * q + (i - 1) * (q * q₂) ∈ Finset.Icc 1 N := by
  have hM₂ : 1 ≤ M₂ := le_trans (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have ha₂ := e142comp_first hin₂ hM₂
  have he := (e142comp_index a q a₂ q₂ i ha₂).symm
  refine ⟨he, ?_⟩
  rw [he]
  exact hin _ (hin₂ i hi)

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R2.H1 := by
  intro N S a q M a₂ q₂ M₂ hin hin₂
  refine ⟨fun i hi ↦ (e142comp_term hin hin₂ hi).2, ?_⟩
  congr 1
  apply Finset.filter_congr
  intro i hi
  have ht := e142comp_term hin hin₂ hi
  rw [Finset.mem_filter, ht.1]
  exact ⟨fun h ↦ ⟨hin₂ i hi, h⟩, fun h ↦ h.2⟩
