import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2

-- Reduction Erdos396.erdos_396.R3.H2.R2.H2.R1 of Erdos396.erdos_396.R3.H2.R2.H2
-- Credit: @Salofe

/-!
# Erdős 396, logarithmic carry window: the published range and the open range

The step asks that for every `k` some `n > k` satisfies two carry conditions: at every prime
`p ≤ k + 1` the total `p`-adic valuation of `n, n - 1, …, n - k` is at most the number of
carries `j ∈ [1, log_p (2n)]` (positions with `p ^ j ≤ 2 * (n % p ^ j)`), and at every prime
`p > k + 1` each single valuation of `n - i` (`i ≤ k`) is at most that number.

The values of `k` are split at `16`.

* `H1` (known): the range `k ≤ 16`. It holds with the single witness `n = 20021368432952099`, the
  least `n` for `k = 16` in OEIS A375077 (J. Dehorty, 2026); proving it needs the full
  factorization of `n (n - 1) ⋯ (n - 16)` and an explicit carry position for every prime power.
* `H2` (open): the same statement for every `k ≥ 17`. This is the open part of Erdős 396.

`H2` is not stronger than the step: it is the step restricted to `k ≥ 17`, so given `H1` the step
and `H2` are equivalent.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1

open Finset

/-- The logarithmic-window carry conditions for `k ≤ 16`, the range of the published record. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 16 → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

/-- The logarithmic-window carry conditions for `k ≥ 17`, the open range. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2.H2 := by
  intro h1 h2 k
  rcases Nat.lt_or_ge k 17 with hk | hk
  · exact h1 k (by omega)
  · exact h2 k hk

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1
