import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2
import Mathlib

/-!
# Step H1 of the reduction Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R2

Send x in ZMod p to x.val + 1, an injective map into Icc 1 p. If the image contained a k-term
progression a, a + d, ..., then d is nonzero (otherwise the progression is a single point, but it
has k terms) and a + 3 d is at most p, so 0 < d < p. Reducing a - 1 + i d modulo p then gives a
k-term progression with nonzero difference inside E, which is excluded. Hence the image is
k-AP-free and its size bounds E.card from above by the maximum r k p.
-/

namespace OMA.Helpers

theorem e142_zmod_unwrap_card_le (k p : ℕ) (hk : 4 ≤ k) (hp : p.Prime)
    (E : Finset (ZMod p))
    (hE : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ Set.IsAPOfLengthFree.maxCard k p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set f : ZMod p → ℕ := fun x => x.val + 1 with hf
  have hinj : Function.Injective f := by
    intro x y hxy
    apply ZMod.val_injective p
    simpa [hf] using hxy
  set S : Finset ℕ := E.image f with hS
  have hSsub : S ⊆ Finset.Icc 1 p := by
    intro y hy
    rw [hS, Finset.mem_image] at hy
    obtain ⟨x, -, rfl⟩ := hy
    have := ZMod.val_lt x
    simp only [hf, Finset.mem_Icc]
    omega
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    intro t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    have hmem : ∀ n : ℕ, n < k → a + n * d ∈ S := by
      intro n hn
      have h1 : a + n * d ∈ t := by
        rw [heq]
        exact ⟨n, by exact_mod_cast hn, by simp⟩
      exact ht h1
    have hd : d ≠ 0 := by
      rintro rfl
      have hsub : t ⊆ {a} := by
        intro x hx
        rw [heq] at hx
        obtain ⟨n, -, hn⟩ := hx
        simp at hn
        simp [← hn]
      have h1 : t.encard ≤ 1 := by
        have := Set.encard_le_encard hsub
        simpa using this
      have h2 : t.encard = (k : ℕ∞) := hcard
      rw [h2] at h1
      have : k ≤ 1 := by exact_mod_cast h1
      omega
    have hIcc : ∀ n : ℕ, n < k → 1 ≤ a + n * d ∧ a + n * d ≤ p := by
      intro n hn
      exact Finset.mem_Icc.mp (hSsub (hmem n hn))
    have ha1 : 1 ≤ a := by simpa using (hIcc 0 (by omega)).1
    have ha3 : a + 3 * d ≤ p := (hIcc 3 (by omega)).2
    have hdp : d < p := by omega
    obtain ⟨a0, rfl⟩ : ∃ a0, a = a0 + 1 := ⟨a - 1, by omega⟩
    apply hE
    refine ⟨(a0 : ZMod p), (d : ZMod p), ?_, ?_⟩
    · intro hd0
      rw [ZMod.natCast_eq_zero_iff] at hd0
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hd0
      omega
    · intro i hi
      have hi' := hmem i hi
      rw [hS, Finset.mem_image] at hi'
      obtain ⟨x, hxE, hx⟩ := hi'
      have hxv : x.val = a0 + i * d := by
        simp only [hf] at hx
        omega
      have hx2 : x = ((a0 + i * d : ℕ) : ZMod p) := by
        rw [← hxv, ZMod.natCast_zmod_val]
      rw [hx2] at hxE
      push_cast at hxE
      exact hxE
  have hbdd : BddAbove {x | ∃ (T : Finset ℕ) (_ : T ⊆ Finset.Icc 1 p)
      (_ : (T : Set ℕ).IsAPOfLengthFree k), T.card = x} := by
    refine ⟨p, ?_⟩
    rintro x ⟨T, hT, -, rfl⟩
    have := Finset.card_le_card hT
    simpa using this
  have hcardE : E.card = S.card := (Finset.card_image_of_injective E hinj).symm
  rw [hcardE]
  unfold Set.IsAPOfLengthFree.maxCard
  exact le_csSup hbdd ⟨S, hSsub, hfree, rfl⟩

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2.H1 := by
  intro k p hk hp E hE
  exact OMA.Helpers.e142_zmod_unwrap_card_le k p hk hp E hE
