import OMAReductions.R_Erdos1052_erdos_1052_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R3 of step Erdos1052.erdos_1052.R1.H2 (Erdős Problem 1052)
-- Credit: @Salofe

/-!
# Bounded exponent of 2 from a bounded number of prime factors

The step asks for a bound on the exponent of 2 in unitary perfect numbers whose odd part is
not squarefree. We trade this parameter for the number of distinct prime factors.

* `H1` (a finiteness theorem in the spirit of Subbarao and Warren): for every `k` there are
  only finitely many unitary perfect numbers with at most `k` distinct prime factors. Reason:
  writing `n` as the product of the prime powers `q` exactly dividing it, unitary perfection
  says `∏ (1 + 1 / q) = 2`, and an equation of this shape in at most `k` unknowns `q ≥ 2` has
  only finitely many solutions (the smallest unknown is bounded in terms of `k`, then induct
  on the number of unknowns with a rational right-hand side).
* `H2` (the open core in the new parameter): the unitary perfect numbers with non-squarefree
  odd part have a bounded number of distinct prime factors.

Given both, the numbers in question lie in one finite set, so their 2-adic valuations are
bounded by the largest one in that set. Conversely `H2` follows from the step, since every
odd prime power exactly dividing `n` contributes a factor 2 to `∏ (1 + q) = 2 n`, so `n` has
at most `padicValNat 2 n + 2` prime factors; so `H2` is not stronger than the step.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3

/-- Finitely many unitary perfect numbers have at most `k` distinct prime factors. -/
def H1 : Prop :=
  ∀ k : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ k}.Finite

/-- The open core: unitary perfect numbers with non-squarefree odd part have a bounded number
of distinct prime factors. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1.H2 := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  obtain ⟨F, hF⟩ := (h1 K).exists_finset
  refine ⟨F.sup (fun n => padicValNat 2 n), fun n hn hsq => ?_⟩
  have hmem : n ∈ F := (hF n).mpr ⟨hn, hK n hn hsq⟩
  exact Finset.le_sup (f := fun n => padicValNat 2 n) hmem

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3
