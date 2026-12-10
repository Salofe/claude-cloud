import OMAReductions.R_Erdos396_erdos_396_R3

-- Reduction Erdos396.erdos_396.R3.H2.R3 of Erdos396.erdos_396.R3.H2
-- Credit: @Salofe

/-!
# Erdős 396, carry form: the digit-sum inequality

The step asks that for every `k` some `n > k` satisfies the carry inequality at every prime `p`:
the total `p`-adic valuation of `n, n - 1, …, n - k` is at most the number of carries when `n` is
added to itself in base `p` (the number of `j ≥ 1` with `p ^ j ≤ 2 * (n % p ^ j)`).

Write `s_p(m)` for the sum of the base-`p` digits of `m`. By Legendre's formula
`(p - 1) v_p(m!) = m - s_p(m)`, so `(p - 1)` times the total valuation of `n, …, n - k` (the
valuation of `n! / (n - k - 1)!`) equals `k + 1 + s_p(n - k - 1) - s_p(n)`. By Kummer's theorem
`(p - 1)` times the number of carries equals `2 s_p(n) - s_p(2n)`.

* `H1` (a lemma, Legendre and Kummer combined): for every prime `p` and `k < n` the carry
  inequality at `p` holds exactly when `k + 1 + s_p(n - k - 1) + s_p(2n) ≤ 3 s_p(n)`.
* `H2` (the open core, an equivalent form): for every `k` some `n > k` satisfies the digit-sum
  inequality `k + 1 + s_p(n - k - 1) + s_p(2n) ≤ 3 s_p(n)` at every prime `p`. With `H1` this is
  equivalent to the step; whether it holds for all `k` is open. At `p = 2` it reads
  `k + 1 + s_2(n - k - 1) ≤ 2 s_2(n)`, since doubling does not change binary digits.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3

/-- The carry inequality at a prime `p` as an inequality between base-`p` digit sums. -/
def H1 : Prop :=
  ∀ p k n : ℕ, p.Prime → k < n →
    (∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card ↔
    k + 1 + (Nat.digits p (n - (k + 1))).sum + (Nat.digits p (2 * n)).sum ≤
      3 * (Nat.digits p n).sum)

/-- The open core: the digit-sum inequality holds at every prime for some `n > k`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    k + 1 + (Nat.digits p (n - (k + 1))).sum + (Nat.digits p (2 * n)).sum ≤
      3 * (Nat.digits p n).sum

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3.H2 := by
  intro h1 h2 k
  obtain ⟨n, hkn, h⟩ := h2 k
  exact ⟨n, hkn, fun p hp => (h1 p k n hp hkn).2 (h p hp)⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R3
