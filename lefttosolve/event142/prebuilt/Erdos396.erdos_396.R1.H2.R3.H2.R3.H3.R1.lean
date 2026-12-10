import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3
import Mathlib

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R1 of Erdos396.erdos_396.R1.H2.R3.H2.R3.H3
-- Credit: @Salofe

/-!
# Erdős 396, smooth-prefix Legendre form: primes above `2k` moved to the cofactor

The step asks that for every `k ≥ 5` some `n > k` satisfies two conditions. At a prime
`p ≤ k` some power `p ^ L` divides `n + 1` and bounds the total `p`-adic valuation of
`n, n - 1, …, n - k`. At a prime `p > k`, the valuation of each `n - i` divisible by `p` is at
most the Legendre sum `∑_{1 ≤ j ≤ log_p (2n)} (⌊2n / p^j⌋ - 2 ⌊n / p^j⌋)`, the exponent of `p`
in `C(2n, n)`.

Each term `⌊2N / p^j⌋ - 2 ⌊N / p^j⌋` is `1` when `p ^ j ≤ 2 (N mod p ^ j)` (a carry at position
`j` when `N` is doubled in base `p`) and `0` otherwise. For a prime `p > 2k` dividing `n - i`
with `i ≤ k`, write `n - i = p ^ v * m` with `v ≥ 1` the valuation. Then `n = p ^ v * m + i`
with `2 i < p`: the last base-`p` digit of `n` is `i`, the next `v - 1` digits are `0`, none of
these positions carries, and the digits above are those of `m` with no incoming carry. So the
Legendre sums of `n` and of `m` are equal.

* `H1` (a lemma on base-`p` digits): if `2 i < p` and `v ≥ 1`, the Legendre sums of
  `p ^ v * m + i` and of `m` are equal.
* `H2` (the open core, an equivalent form): the step with the condition at the primes `p > 2k`
  stated on the cofactor `(n - i) / p ^ v`. With `H1` it is equivalent to the step; whether it
  holds for all `k` is open (Erdős 396).
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1

/-- Shifting by a power of `p` and adding a small last digit keeps the Legendre sum. -/
def H1 : Prop :=
  ∀ p i v m : ℕ, p.Prime → 2 * i < p → 0 < v →
    ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * (p ^ v * m + i))),
        ((2 * (p ^ v * m + i)) / p ^ j - 2 * ((p ^ v * m + i) / p ^ j)) =
      ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * m)), ((2 * m) / p ^ j - 2 * (m / p ^ j))

/-- The core with the condition at the primes `p > 2k` stated on the cofactor. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    (∃ L : ℕ → ℕ, ∀ p : ℕ, p.Prime → p ≤ k →
      p ^ L p ∣ n + 1 ∧ ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ L p) ∧
    (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * ((n - i) / p ^ padicValNat p (n - i)))),
          ((2 * ((n - i) / p ^ padicValNat p (n - i))) / p ^ j -
            2 * (((n - i) / p ^ padicValNat p (n - i)) / p ^ j)))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3.H3 := by
  intro h1 h2 k hk
  obtain ⟨n, hkn, hs, hm, hl⟩ := h2 k hk
  refine ⟨n, hkn, hs, fun p hp hkp i hik hdvd => ?_⟩
  rcases le_or_gt p (2 * k) with hpk | hpk
  · exact hm p hp hkp hpk i hik hdvd
  · have := Fact.mk hp
    have hpv : p ^ padicValNat p (n - i) ∣ n - i := pow_padicValNat_dvd
    have hv : 0 < padicValNat p (n - i) :=
      one_le_padicValNat_of_dvd (by omega) hdvd
    have hmul : p ^ padicValNat p (n - i) * ((n - i) / p ^ padicValNat p (n - i)) =
        n - i := Nat.mul_div_cancel' hpv
    have hn : p ^ padicValNat p (n - i) * ((n - i) / p ^ padicValNat p (n - i)) + i =
        n := by omega
    have hc := h1 p i (padicValNat p (n - i)) ((n - i) / p ^ padicValNat p (n - i)) hp
      (by omega) hv
    rw [hn] at hc
    rw [hc]
    exact hl p hp hpk i hik hdvd

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1
