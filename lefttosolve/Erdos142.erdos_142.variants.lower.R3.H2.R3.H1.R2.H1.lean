import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2
import Mathlib

/-!
# Step H1 of the reduction Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2

Map x in ZMod p to x.val + 1; this is injective with image inside Icc 1 p. Suppose the image
held a 4-term progression a, a + d, a + 2 d, a + 3 d. The difference d is nonzero, since the
progression has four elements, and a + 3 d is at most p with a at least 1, so 0 < d < p.
Then (a - 1) + i d, read modulo p, is a 4-term progression of ZMod p with nonzero difference
lying in E, which the hypothesis forbids. So the image is 4-AP-free, and E.card is at most r 4 p.
-/

namespace OMA.Helpers

theorem e142_four_ap_zmod_unwrap (p : ℕ) (hp : p.Prime) (E : Finset (ZMod p))
    (hE : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ Set.IsAPOfLengthFree.maxCard 4 p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set g : ZMod p → ℕ := fun x => x.val + 1 with hg
  have hginj : Function.Injective g := by
    intro x y hxy
    apply ZMod.val_injective p
    simpa [hg] using hxy
  set T : Finset ℕ := E.image g with hT
  have hTsub : T ⊆ Finset.Icc 1 p := by
    intro y hy
    rw [hT, Finset.mem_image] at hy
    obtain ⟨x, -, rfl⟩ := hy
    have := ZMod.val_lt x
    simp only [hg, Finset.mem_Icc]
    omega
  have hTfree : (T : Set ℕ).IsAPOfLengthFree 4 := by
    intro s hs hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    have hin : ∀ n : ℕ, n < 4 → a + n * d ∈ T := by
      intro n hn
      have h1 : a + n * d ∈ s := by
        rw [heq]
        exact ⟨n, by exact_mod_cast hn, by simp⟩
      exact hs h1
    have hd : d ≠ 0 := by
      rintro rfl
      have hsingle : s ⊆ {a} := by
        intro x hx
        rw [heq] at hx
        obtain ⟨n, -, hn⟩ := hx
        simp at hn
        simp [← hn]
      have hle : s.encard ≤ 1 := by
        have := Set.encard_le_encard hsingle
        simpa using this
      have heq4 : s.encard = ((4 : ℕ) : ℕ∞) := hcard
      rw [heq4] at hle
      have : (4 : ℕ) ≤ 1 := by exact_mod_cast hle
      omega
    have hrange : ∀ n : ℕ, n < 4 → 1 ≤ a + n * d ∧ a + n * d ≤ p := by
      intro n hn
      exact Finset.mem_Icc.mp (hTsub (hin n hn))
    have ha1 : 1 ≤ a := by simpa using (hrange 0 (by omega)).1
    have ha3 : a + 3 * d ≤ p := (hrange 3 (by omega)).2
    have hdp : d < p := by omega
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    apply hE
    refine ⟨(b : ZMod p), (d : ZMod p), ?_, ?_⟩
    · intro hd0
      rw [ZMod.natCast_eq_zero_iff] at hd0
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hd0
      omega
    · intro i hi
      have hi' := hin i hi
      rw [hT, Finset.mem_image] at hi'
      obtain ⟨x, hxE, hx⟩ := hi'
      have hxval : x.val = b + i * d := by
        simp only [hg] at hx
        omega
      have hxcast : x = ((b + i * d : ℕ) : ZMod p) := by
        rw [← hxval, ZMod.natCast_zmod_val]
      rw [hxcast] at hxE
      push_cast at hxE
      exact hxE
  have hbdd : BddAbove {x | ∃ (U : Finset ℕ) (_ : U ⊆ Finset.Icc 1 p)
      (_ : (U : Set ℕ).IsAPOfLengthFree 4), U.card = x} := by
    refine ⟨p, ?_⟩
    rintro x ⟨U, hU, -, rfl⟩
    have := Finset.card_le_card hU
    simpa using this
  have hcardE : E.card = T.card := (Finset.card_image_of_injective E hginj).symm
  rw [hcardE]
  unfold Set.IsAPOfLengthFree.maxCard
  exact le_csSup hbdd ⟨T, hTsub, hTfree, rfl⟩

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2.H1 := by
  intro p hp E hE
  exact OMA.Helpers.e142_four_ap_zmod_unwrap p hp E hE
