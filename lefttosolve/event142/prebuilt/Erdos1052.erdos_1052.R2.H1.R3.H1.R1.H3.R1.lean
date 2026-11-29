import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R1.H3.R1 of Erdos1052.erdos_1052.R2.H1.R3.H1.R1.H3
-- Credit: @Salofe

/-!
# Erdős 1052: the 2-adic and odd parts of the unitary balance equation

Write `n = 2 ^ a * ∏ q ^ e_q * ∏ p` (repeated odd primes `q ∈ R`, simple odd primes `p ∈ S`).
The node asks for a uniform bound on `R.card` given the unitary balance equation
`(1 + 2 ^ a) ∏ (1 + q ^ e_q) ∏ (1 + p) = 2 ^ (a + 1) ∏ q ^ e_q ∏ p` and the cross-divisibility
of every repeated prime power.

* `H1` (a structural lemma: the lifting-the-exponent lemma at the prime 2 applied to the
  balance equation). Comparing 2-adic valuations of both sides gives the exact identity
  `a + 1 = ∑ v_2(1 + q ^ e_q) + ∑ v_2(1 + p)`, since `1 + 2 ^ a` and all `q`, `p` are odd.
  Each term is computed by lifting the exponent at 2: for an odd base `q`, an even exponent
  gives `v_2(1 + q ^ e) = 1` (an odd square is `1 mod 8`), and an odd exponent gives
  `v_2(1 + q ^ e) = v_2(1 + q)` (the cofactor `1 - q + q ^ 2 - ... + q ^ (e - 1)` is a sum of
  `e` odd terms). Comparing the odd parts gives `1 + 2 ^ a ∣ ∏ q ^ e_q ∏ p`, since
  `1 + 2 ^ a` is coprime to `2 ^ (a + 1)`. This sharpens the count `R.card + 3 ≤ a` of the
  parent into an equation in which every repeated prime of even exponent costs exactly one
  factor 2.
* `H2` (the open core): the node with these 2-adic and odd-part relations as extra
  hypotheses. It has more hypotheses than the node, so it is not stronger than the node.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R1

-- Lifting the exponent at 2 for the unitary balance: the exact 2-adic valuation identity,
-- the valuation of each factor 1 + q ^ e_q, and the odd part divisibility.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    3 ≤ n.factorization 2 →
    (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (n.factorization 2 + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    n.factorization 2 + 1 =
        (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) +
          ∑ p ∈ S, (1 + p).factorization 2 ∧
      (∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) ∧
      (∀ q ∈ R, Odd (n.factorization q) →
        (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2) ∧
      (1 + 2 ^ n.factorization 2) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p)

-- The open core: a uniform bound on the number of repeated odd primes, given the parent
-- invariants together with the exact 2-adic and odd-part relations of H1.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    3 ≤ n.factorization 2 →
    R.card + 3 ≤ n.factorization 2 →
    (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (n.factorization 2 + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    (∀ q ∈ R, 2 ≤ n.factorization q ∧ q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) *
        (∏ p ∈ S, (1 + p))) →
    n.factorization 2 + 1 =
        (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) +
          ∑ p ∈ S, (1 + p).factorization 2 →
    (∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) →
    (∀ q ∈ R, Odd (n.factorization q) →
      (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2) →
    (1 + 2 ^ n.factorization 2) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    R.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1.H3 := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  refine ⟨K, fun n hn h4 ha3 hRc hbal hdvd => ?_⟩
  obtain ⟨hv, hev, hodd, hm⟩ := h1 n hn h4 ha3 hbal
  exact hK n hn h4 ha3 hRc hbal hdvd hv hev hodd hm

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R1
