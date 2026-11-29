import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R3.H2.R3.H3.R1 of Erdos1052.erdos_1052.R3.H2.R3.H3
-- Credit: @Salofe

/-!
# Erdős 1052, the 2-adic core: three prime factors classified, four or more open

The step asks for one bound `B` that works for every `n > 0` with
`∏ (1 + p ^ a_p) = 2 n` over the primes `p` of `n` (`a_p` the exponent of `p` in `n`; these
are the unitary perfect numbers). It bounds two quantities: the number of odd primes `p` of `n`
with `a_p` even or `p % 4 = 1`, and the sum of the 2-adic valuations of `1 + p ^ a_p` over the
other odd primes of `n`.

The solutions `n` are split by their number of distinct prime factors.

* `H1` (a finite classification, as in Subbarao and Warren 1966): a solution with at most three
  distinct prime factors is `6`, `60` or `90`. With unitary prime-power parts `a < b < c`, the
  equation `(1 + a) (1 + b) (1 + c) = 2 a b c` forces `a ≤ 3`, then `b ≤ 6`, and the remaining
  linear equation in `c` leaves `(2, 5, 9)` and `(3, 4, 5)` once coprimality is used; one part
  is impossible and two parts give only `(2, 3)`.
* `H2` (the open core): the same two quantities are uniformly bounded over the solutions with at
  least four distinct prime factors. All known unitary perfect numbers beyond `90` (`87360` and
  larger) have at least five distinct prime factors; whether there are infinitely many is open.

For the three small solutions the bound `180` suffices: the count is at most the number of prime
factors, and the 2-adic sum is at most the 2-adic valuation of `∏ (1 + p ^ a_p) = 2 n`, which is
below `2 n ≤ 180`. `H2` is the step restricted to four or more prime factors, so it is not
stronger than the step.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1

open Finset
open scoped BigOperators

/-- The solutions of `∏ (1 + p ^ a_p) = 2 n` with at most three distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    n.primeFactors.card ≤ 3 → n = 6 ∨ n = 60 ∨ n = 90

/-- The open core: the step's two quantities are bounded once there are at least four distinct
prime factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    4 ≤ n.primeFactors.card →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card ≤ B ∧
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
        (1 + p ^ n.factorization p).factorization 2 ≤ B

/-- Any sub-sum of the 2-adic valuations of the factors `1 + p ^ a_p` is at most the 2-adic
valuation of `2 n`. -/
lemma sub_sum_le_two_adic (n : ℕ) (S : Finset ℕ) (hS : S ⊆ n.primeFactors)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 ≤ (2 * n).factorization 2 := by
  have h1 : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  rw [← hprod, h1]
  exact Finset.sum_le_sum_of_subset hS

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3.H3 := by
  intro h1 h2
  obtain ⟨B, hB⟩ := h2
  refine ⟨max B 180, fun n hn hprod => ?_⟩
  rcases Nat.lt_or_ge n.primeFactors.card 4 with hc | hc
  · have hsmall : n ≤ 90 := by
      rcases h1 n hn hprod (by omega) with rfl | rfl | rfl <;> norm_num
    constructor
    · have := Finset.card_filter_le n.primeFactors
        (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))
      omega
    · have hle := sub_sum_le_two_adic n
        (n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)))
        (Finset.filter_subset _ _) hprod
      have hlt : (2 * n).factorization 2 < 2 * n := Nat.factorization_lt _ (by omega)
      omega
  · obtain ⟨hb1, hb2⟩ := hB n hn hprod hc
    exact ⟨le_trans hb1 (le_max_left _ _), le_trans hb2 (le_max_left _ _)⟩

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1
