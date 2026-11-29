import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1 of Erdos1052.erdos_1052.R3.H2.R2.H2
-- Credit: @Salofe

/-!
# Erdős 1052, bounded prime factors: small exponent of 2 classified, large exponent open

The node asks for a bound `K` on the number of distinct prime factors of every unitary perfect
number `n`, that is every `n` with `∏ (1 + q) = 2 n` over the prime powers `q` exactly dividing
`n`. The unitary perfect numbers are split by the exponent of `2` in `n`.

* `H1` (classical, in the line of Subbarao and Warren): the unitary perfect numbers whose
  exponent of `2` is at most `4` are `6`, `60` and `90`. Every odd prime power exactly dividing
  `n` makes `1 + q` even, so an exponent `a` allows at most `a + 2` distinct prime factors; and
  the unitary perfect numbers with at most six distinct prime factors are `6`, `60`, `90` and
  `87360 = 2^6 * 3 * 5 * 7 * 13`, whose exponent of `2` is `6`.
* `H2` (the open core): the node restricted to exponent of `2` at least `5`, so it is not
  stronger than the node. Whether the number of prime factors is bounded is open; it is
  equivalent to the finiteness of the set of unitary perfect numbers.

Given both, the bound is `max K 3`, since `6`, `60` and `90` have `2`, `3` and `3` distinct
prime factors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1

/-- The unitary perfect numbers with exponent of 2 at most 4 are 6, 60 and 90. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n ≤ 4 → n = 6 ∨ n = 60 ∨ n = 90

/-- The open core: bounded number of prime factors once the exponent of 2 is at least 5. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ padicValNat 2 n →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2.H2 := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  refine ⟨max K 3, fun n hn => ?_⟩
  rcases Nat.lt_or_ge (padicValNat 2 n) 5 with hv | hv
  · have c6 : (6 : ℕ).primeFactors.card = 2 := by
      simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
    have c60 : (60 : ℕ).primeFactors.card = 3 := by
      simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
    have c90 : (90 : ℕ).primeFactors.card = 3 := by
      simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
    rcases h1 n hn (by omega) with rfl | rfl | rfl <;> omega
  · exact le_trans (hK n hn hv) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1
