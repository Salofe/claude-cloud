import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R3.H1.R2 of step
-- Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R3.H1
-- Credit: @Salofe

/-!
# Cyclic transference plus the amplified 4-AP increment in `ZMod q`

The step asks for the amplified 4-AP density increment for 4-AP-free subsets `S` of
`[1, N]`. Fourier-analytic proofs of such increments work in a cyclic group `ZMod q`
with `q` a prime of size comparable to `N`. We split the step into two lemmas.

1. `H1` (Bertrand-prime cyclic transference): for every 4-AP-free `S ⊆ [1, N]` there
   is a prime `q` with `2 N < q ≤ 4 N` such that reduction mod `q` is injective on `S`
   and the image of `S` in `ZMod q` contains no 4-term progression with nonzero common
   difference. The proof needs Bertrand's postulate and a lifting argument: since
   `q > 2 N` there is no wraparound, so every cyclic progression of residues of `S`
   comes from a genuine integer 4-AP (increasing or decreasing).
2. `H2` (amplified 4-AP increment in the cyclic setting): the same increment as the
   step, but assuming only that `S` reduced modulo a prime `q ∈ (2 N, 4 N]` is free
   of cyclic 4-APs with nonzero difference. This is the setting in which the
   `U^3`-inverse theorem machinery operates.

`main` takes the constants of `H2`, produces the prime `q` with `H1`, and applies `H2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3_H1_R2

/-- Bertrand-prime cyclic transference of 4-AP-freeness: a 4-AP-free subset of
`[1, N]` embeds injectively into `ZMod q` for some prime `q ∈ (2 N, 4 N]`, and its image
contains no 4-term arithmetic progression with nonzero common difference. -/
def H1 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), 1 ≤ N → S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S) →
    ∃ q : ℕ, q.Prime ∧ 2 * N < q ∧ q ≤ 4 * N ∧
      (S.image (fun x : ℕ ↦ (x : ZMod q))).card = S.card ∧
      ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →
        a + (i : ZMod q) * d ∈ S.image (fun x : ℕ ↦ (x : ZMod q))

/-- Amplified 4-AP density increment in the cyclic setting: as in the step, but the
4-AP-freeness hypothesis is replaced by freeness of the image of `S` in `ZMod q` from
cyclic 4-term progressions with nonzero difference, for a prime `q ∈ (2 N, 4 N]`. -/
def H2 : Prop :=
  ∃ (β η K T R₀ : ℝ), 0 < β ∧ β < 1 ∧ 0 < η ∧ η < 1 ∧ 0 < K ∧
    ∀ (N q : ℕ) (S : Finset ℕ), q.Prime → 2 * N < q → q ≤ 4 * N →
      2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →
          a + (i : ZMod q) * d ∈ S.image (fun x : ℕ ↦ (x : ZMod q))) →
      let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
      T < p → K * p ^ β + R₀ ≤ Real.log (Real.log (N : ℝ)) →
      ∃ (a r M : ℕ), 0 < r ∧ 2 ≤ M ∧
        (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * r ∈ Finset.Icc 1 N) ∧
        let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * r ∈ S)
        let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
        0 < U.card ∧ p' ≤ (1 - η) * p ∧
          Real.log (Real.log (N : ℝ)) - K * p ^ β ≤ Real.log (Real.log (M : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3.H1 := by
  intro htrans hcyc
  obtain ⟨β, η, K, T, R₀, hβ0, hβ1, hη0, hη1, hK, hstep⟩ := hcyc
  refine ⟨β, η, K, T, R₀, hβ0, hβ1, hη0, hη1, hK, ?_⟩
  intro N S hN hS hcard hfree
  obtain ⟨q, hq, hq1, hq2, -, hfreeq⟩ := htrans N S (by omega) hS hfree
  exact hstep N q S hq hq1 hq2 hN hS hcard hfreeq

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3_H1_R2
