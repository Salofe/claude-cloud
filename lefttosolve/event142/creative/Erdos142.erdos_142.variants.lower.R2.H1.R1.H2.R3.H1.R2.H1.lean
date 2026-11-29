import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R2
import Mathlib

/-!
Step H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R3.H1.R2: a progression of
residues modulo `p > 2N` with nonzero step, whose terms come from `S ⊆ [1, N]`, lifts to a
progression of `S` in the integers with positive step.

Proof: pick preimages `x i ∈ S`. Consecutive differences `x (i+1) - x i` lie in `[-N, N]` and are
all congruent to the step modulo `p`, so any two of them differ by a multiple of `p` of absolute
value at most `2N < p`, hence they are equal. The common difference is nonzero because the step is
nonzero modulo `p`. A negative difference is turned positive by reading the terms backwards.
-/

namespace OMA.Helpers

/-- Consecutive gaps of residues lifted from `[0, N]` modulo `p > 2N` are all equal. -/
lemma e142cyc_gap (k N p : ℕ) (hp : 2 * N < p) (x : ℕ → ℕ) (hx : ∀ i < k, x i ≤ N)
    (a d : ZMod p) (hxa : ∀ i < k, (x i : ZMod p) = a + (i : ZMod p) * d) :
    ∀ i, i + 1 < k → (x (i + 1) : ℤ) - x i = (x 1 : ℤ) - x 0 := by
  intro i hi
  have h0 := hxa 0 (by omega)
  have h1 := hxa 1 (by omega)
  have hi0 := hxa i (by omega)
  have hi1 := hxa (i + 1) hi
  set u : ℤ := ((x (i + 1) : ℤ) - x i) - ((x 1 : ℤ) - x 0) with hu
  have hcast : ((u : ℤ) : ZMod p) = 0 := by
    rw [hu]
    push_cast
    rw [h0, h1, hi0, hi1]
    push_cast
    ring
  have hdvd : (p : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hcast
  have b0 := hx 0 (by omega)
  have b1 := hx 1 (by omega)
  have bi0 := hx i (by omega)
  have bi1 := hx (i + 1) hi
  have habs : |u| < (p : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

/-- The lifted residues form an integer progression with a nonzero difference. -/
lemma e142cyc_lift (k N p : ℕ) (hk : 2 ≤ k) (hp : 2 * N < p) (x : ℕ → ℕ)
    (hx : ∀ i < k, x i ≤ N) (a d : ZMod p) (hd : d ≠ 0)
    (hxa : ∀ i < k, (x i : ZMod p) = a + (i : ZMod p) * d) :
    (∀ i < k, (x i : ℤ) = x 0 + i * ((x 1 : ℤ) - x 0)) ∧ (x 1 : ℤ) ≠ x 0 := by
  have hgap := e142cyc_gap k N p hp x hx a d hxa
  refine ⟨?_, ?_⟩
  · intro i
    induction i with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hgap n hn
      push_cast
      linear_combination h2 + h1
  · intro he
    have h0 := hxa 0 (by omega)
    have h1 := hxa 1 (by omega)
    have hn : x 1 = x 0 := by exact_mod_cast he
    have : (x 1 : ZMod p) = (x 0 : ZMod p) := by rw [hn]
    rw [h0, h1] at this
    apply hd
    simpa using this

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R2.H1 := by
  intro k N p S hk hp hS ⟨a, d, hd, hA⟩
  have hpre : ∀ i, ∃ y : ℕ, i < k → y ∈ S ∧ (y : ZMod p) = a + (i : ZMod p) * d := by
    intro i
    by_cases hi : i < k
    · obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp (hA i hi)
      exact ⟨y, fun _ => ⟨hy, hyc⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using hpre
  have hxN : ∀ i < k, x i ≤ N := fun i hi => (Finset.mem_Icc.mp (hS (hx i hi).1)).2
  obtain ⟨hlin, hne⟩ :=
    e142cyc_lift k N p hk hp x hxN a d hd (fun i hi => (hx i hi).2)
  set e : ℤ := (x 1 : ℤ) - x 0 with he
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- negative difference: read the progression backwards from the last term
    refine ⟨x (k - 1), (-e).toNat, by omega, fun i hi => ?_⟩
    have hm : k - 1 - i < k := by omega
    have hidx : x (k - 1) + i * (-e).toNat = x (k - 1 - i) := by
      have h1 := hlin (k - 1) (by omega)
      have h2 := hlin (k - 1 - i) hm
      have ht : (((-e).toNat : ℕ) : ℤ) = -e := Int.toNat_of_nonneg (by omega)
      have hc1 : (((k - 1 : ℕ)) : ℤ) = (k : ℤ) - 1 := by omega
      have hc2 : (((k - 1 - i : ℕ)) : ℤ) = (k : ℤ) - 1 - i := by omega
      have : ((x (k - 1) + i * (-e).toNat : ℕ) : ℤ) = (x (k - 1 - i) : ℤ) := by
        push_cast
        rw [ht, h1, h2, hc1, hc2]
        ring
      exact_mod_cast this
    rw [hidx]
    exact (hx _ hm).1
  · refine ⟨x 0, e.toNat, by omega, fun i hi => ?_⟩
    have hidx : x 0 + i * e.toNat = x i := by
      have h1 := hlin i hi
      have ht : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg (by omega)
      have : ((x 0 + i * e.toNat : ℕ) : ℤ) = (x i : ℤ) := by
        push_cast
        rw [ht, h1]
      exact_mod_cast this
    rw [hidx]
    exact (hx i hi).1
