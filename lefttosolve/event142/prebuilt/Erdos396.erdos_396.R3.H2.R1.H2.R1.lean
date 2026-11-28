import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1
import Mathlib

-- Reduction Erdos396.erdos_396.R3.H2.R1.H2.R1 of Erdos396.erdos_396.R3.H2.R1.H2
-- Credit: @Salofe

/-!
# Erdős 396, smooth-prefix carry form: the published range and the open range

The step asks that for every `k` there are a bound `B`, some `n > k` and exponents `L p` such that
every prime `p ≤ B` has `p ^ L p ∣ n + 1` with the total `p`-adic valuation of
`n, n - 1, …, n - k` at most `L p`, and every prime `p > B` satisfies the carry inequality
(that total valuation is at most the number of carries when `n` is added to itself in base `p`).

The values of `k` are split at `16`.

* `H1` (known): the range `k ≤ 16`. The least `n` for `k = 16` in OEIS A375077 is
  `20021368432952099` (J. Dehorty, 2026), and the same `n` serves every smaller `k`. With `B = 0`
  the first clause is empty, and the carry inequality at every prime is checked from the full
  factorization of `n (n - 1) ⋯ (n - 16)`.
* `H2` (open): the same statement for `k ≥ 17`. It is literally the target restricted to
  `k ≥ 17`, so it is not stronger than the target, and given `H1` the two are equivalent.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1

open Finset

/-- The smooth-prefix carry statement for `k ≤ 16`, the range of the published record. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 16 → ∃ B n : ℕ, k < n ∧ ∃ L : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → p ≤ B →
      p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p) ∧
    (∀ p : ℕ, p.Prime → B < p →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

/-- The smooth-prefix carry statement for `k ≥ 17`, the open range. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k → ∃ B n : ℕ, k < n ∧ ∃ L : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → p ≤ B →
      p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p) ∧
    (∀ p : ℕ, p.Prime → B < p →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1.H2 := by
  intro h1 h2 k
  rcases Nat.lt_or_ge k 17 with hk | hk
  · exact h1 k (by omega)
  · exact h2 k hk

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1
