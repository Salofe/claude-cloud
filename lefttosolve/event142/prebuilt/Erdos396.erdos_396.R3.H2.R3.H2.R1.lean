import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3
import Mathlib

-- Reduction Erdos396.erdos_396.R3.H2.R3.H2.R1 of Erdos396.erdos_396.R3.H2.R3.H2
-- Credit: @Salofe

/-!
# Erdős 396, Legendre form: the published range and the open range

The step asks that for every `k` some `n > k` satisfies, at every prime `p`, the inequality
between the total `p`-adic valuation of `n, n - 1, …, n - k` and Legendre's floor-quotient
difference sum for the central binomial coefficient, `∑_{j=1}^{2n} (⌊2n/p^j⌋ - 2⌊n/p^j⌋)`.

The values of `k` are split at `16`.

* `H1` (known): the range covered by the published record. The least `n` for `k = 16` in
  OEIS A375077 is `20021368432952099`, found by J. Dehorty in 2026, and the same `n` serves every
  smaller `k`, since a shorter block of factors has smaller valuations. Proving `H1` needs the
  factorization of the 17 factors and, at each prime, enough base-`p` carry positions
  (each such position contributes exactly `1` to the Legendre sum).
* `H2` (open): the range `k ≥ 17`. It is not stronger than the step: it is the step restricted
  to `k ≥ 17`, and given `H1` the two are equivalent.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1

open Finset

/-- The Legendre-form inequality for `k ≤ 16`, the range of the published record. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 16 → ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- The Legendre-form inequality for `k ≥ 17`, the open range. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k → ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3.H2 := by
  intro h1 h2 k
  rcases Nat.lt_or_ge k 17 with hk | hk
  · exact h1 k (by omega)
  · exact h2 k hk

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1
