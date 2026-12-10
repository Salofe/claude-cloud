import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1 (Erdős Problem 1052)
-- Credit: @Salofe

/-!
# The subfamily with 5, 7 and 19 dividing n: exponent of 2 versus number of prime factors

The step asks for a bound on the exponent `a = v₂(n)` over a residue family of unitary perfect
numbers `n` (non-squarefree odd part, admissible set `S` of odd primes whose square divides
`n`, `4 ∣ a`, `3, 5, 7, 19 ∣ n`, and a condition on every admissible `N ⊇ S`). We trade the
exponent of 2 for the number of distinct prime factors.

* `H1` (a finiteness theorem in the spirit of Subbarao and Warren): for every `k` only finitely
  many unitary perfect numbers have at most `k` distinct prime factors, because unitary
  perfection says `∏ (1 + 1 / q) = 2` over the prime powers `q` exactly dividing `n`, and such
  an equation in a bounded number of unknowns `q ≥ 2` has finitely many solutions.
  This is a known theorem; we prove it.
* `H2` (the open core in the new parameter): the numbers of the family have a bounded number of
  distinct prime factors.

With both, the family lies in one finite set, and the largest 2-adic valuation in that set
bounds `a`. `H2` is not stronger than the step: every odd prime power exactly dividing `n`
puts a factor 2 into `∏ (1 + q) = 2 n`, so `n` has at most `a + 2` distinct prime factors.
Given `H1`, the two statements are equivalent; `H2` stays open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3

/-- Finitely many unitary perfect numbers have at most `k` distinct prime factors. -/
def H1 : Prop :=
  ∀ k : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ k}.Finite

/-- The core: the numbers of the family have a bounded number of distinct prime factors. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  obtain ⟨F, hF⟩ := (h1 K).exists_finset
  refine ⟨F.sup (fun n => padicValNat 2 n), ?_⟩
  intro n hn hsq S hS hz hprod h4 h3 h5 h7 h19 hN
  have hmem : n ∈ F := (hF n).mpr ⟨hn, hK n hn hsq S hS hz hprod h4 h3 h5 h7 h19 hN⟩
  exact Finset.le_sup (f := fun n => padicValNat 2 n) hmem

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3
