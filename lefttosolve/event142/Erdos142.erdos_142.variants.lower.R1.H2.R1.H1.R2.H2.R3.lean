import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R3 of Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2
-- Credit: @Salofe

/-!
# Erdős 142, density increment for `k ≥ 6`: halving the parameter in two milder steps

For a progression-free `S ⊆ [1, N]` write `p = max 2 (log (2N / |S|))`. The step asks, for each
`k ≥ 6`, for a density increment that passes to a progression of length `M` on which the relative
set `U` has parameter `p' ≤ p / 2`, losing at most `D √p` on the scale `log log N`.

This reduction asks only for the milder increment `p' ≤ 7p/10` (with its own constants) and
iterates it twice: `(7/10)^2 = 49/100 ≤ 1/2`, and the two losses `D √p + D √p'` add up to at most
`2 D √p`. When the first increment already lands at or below `p / 2`, or below the threshold where
the increment applies, one step suffices.

* `H1` (known, proved separately): composition of progressions. If `a + (i-1) q`, `i ∈ [1, M]`,
  lies in `[1, N]` and `a₂ + (i-1) q₂`, `i ∈ [1, M₂]`, lies in `[1, M]`, then the composed
  progression `a + (a₂ - 1) q + (i-1) q q₂` lies in `[1, N]`, and its relative set with respect to
  `S` has the same size as the relative set, with respect to the first relative set `U`, of the
  inner progression. This is what lets the second increment, found inside `U ⊆ [1, M]`, be read
  back in `[1, N]`.
* `H2` (open): the milder increment `p' ≤ 7p/10` for each `k ≥ 6`. It follows at once from the
  step (`p / 2 ≤ 7p/10`), so it is not stronger than the step; it is open for the same reasons
  (increments of this strength for long progressions are beyond the known higher-order Fourier
  bounds of Leng, Sah and Sawhney).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3

open Filter

/-- Composition of progressions: the composed progression stays in `[1, N]`, and its relative set
in `S` is as large as the relative set of the inner progression in the first relative set. -/
def H1 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ) (a q M a₂ q₂ M₂ : ℕ),
    (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) →
    (∀ i ∈ Finset.Icc 1 M₂, a₂ + (i - 1) * q₂ ∈ Finset.Icc 1 M) →
    (∀ i ∈ Finset.Icc 1 M₂, a + (a₂ - 1) * q + (i - 1) * (q * q₂) ∈ Finset.Icc 1 N) ∧
    ((Finset.Icc 1 M₂).filter (fun i ↦ a + (a₂ - 1) * q + (i - 1) * (q * q₂) ∈ S)).card =
      ((Finset.Icc 1 M₂).filter (fun i ↦ a₂ + (i - 1) * q₂ ∈
        (Finset.Icc 1 M).filter (fun j ↦ a + (j - 1) * q ∈ S))).card

/-- The milder increment `p' ≤ 7p/10` for each length at least six. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ D L T : ℝ, 0 < D ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
    T < p → L * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) →
    ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧
      (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
      let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)
      let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
      0 < U.card ∧ p' ≤ 7 * p / 10 ∧
        Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + D * Real.sqrt p

/-- The relative set of a progression inside a progression-free set is progression-free. -/
lemma rel_free {k a q M : ℕ} {S : Finset ℕ} (hq : 0 < q)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ¬ ∃ a' d : ℕ, 0 < d ∧ ∀ i < k,
      a' + i * d ∈ (Finset.Icc 1 M).filter (fun j ↦ a + (j - 1) * q ∈ S) := by
  rintro ⟨a', d, hd, h⟩
  by_cases hk : k = 0
  · exact hfree ⟨0, 1, one_pos, fun i hi ↦ absurd hi (by omega)⟩
  have h0 := Finset.mem_filter.mp (h 0 (by omega))
  have ha' : 1 ≤ a' := by
    have := (Finset.mem_Icc.mp h0.1).1
    simpa using this
  refine hfree ⟨a + (a' - 1) * q, d * q, Nat.mul_pos hd hq, fun i hi ↦ ?_⟩
  have hi' := (Finset.mem_filter.mp (h i hi)).2
  have he : a + (a' + i * d - 1) * q = a + (a' - 1) * q + i * (d * q) := by
    have : a' + i * d - 1 = (a' - 1) + i * d := by omega
    rw [this]
    ring
  rwa [he] at hi'

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨D, L, T, hD, hinc⟩ := h2 k hk
  refine ⟨2 * D, |L| + D, 2 * |T|, by positivity, ?_⟩
  intro N S hN hS hpos hfree p hT hL
  have hp2 : (2 : ℝ) ≤ p := le_max_left _ _
  have hsp : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hTp : T < p := lt_of_le_of_lt (le_trans (le_abs_self T) (by linarith [abs_nonneg T])) hT
  have hLp : L * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) := by
    have : L * Real.sqrt p ≤ (|L| + D) * Real.sqrt p :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self L]) hsp
    linarith
  obtain ⟨a, q, M, hq, hM, hin, hU⟩ := hinc N S hN hS hpos hfree hTp hLp
  obtain ⟨hUpos, hp1, hll⟩ := hU
  set U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S) with hUdef
  set p1 := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ))) with hp1def
  by_cases hcase : p1 ≤ p / 2
  · refine ⟨a, q, M, hq, hM, hin, hUpos, hcase, ?_⟩
    nlinarith
  replace hcase := lt_of_not_ge hcase
  have hp1p : p1 ≤ p := by linarith
  have hT1 : T < p1 := by
    have : 2 * T ≤ 2 * |T| := by linarith [le_abs_self T]
    linarith
  have hsq : Real.sqrt p1 ≤ Real.sqrt p := Real.sqrt_le_sqrt hp1p
  have hL1 : L * Real.sqrt p1 ≤ Real.log (Real.log (M : ℝ)) := by
    have e1 : L * Real.sqrt p1 ≤ |L| * Real.sqrt p1 :=
      mul_le_mul_of_nonneg_right (le_abs_self L) (Real.sqrt_nonneg _)
    have e2 : |L| * Real.sqrt p1 ≤ |L| * Real.sqrt p :=
      mul_le_mul_of_nonneg_left hsq (abs_nonneg L)
    nlinarith
  have hUsub : U ⊆ Finset.Icc 1 M := Finset.filter_subset _ _
  obtain ⟨a₂, q₂, M₂, hq₂, hM₂, hin₂, hU₂⟩ :=
    hinc M U hM hUsub hUpos (rel_free hq hfree) hT1 hL1
  obtain ⟨hU₂pos, hp₂, hll₂⟩ := hU₂
  obtain ⟨hcomp, hcard⟩ := h1 N S a q M a₂ q₂ M₂ hin hin₂
  refine ⟨a + (a₂ - 1) * q, q * q₂, M₂, Nat.mul_pos hq hq₂, hM₂, hcomp, ?_⟩
  dsimp only
  rw [hcard]
  refine ⟨hU₂pos, ?_, ?_⟩
  · have : 7 * p1 / 10 ≤ 7 * (7 * p / 10) / 10 := by linarith
    linarith
  · have : D * Real.sqrt p1 ≤ D * Real.sqrt p := mul_le_mul_of_nonneg_left hsq hD.le
    linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3
