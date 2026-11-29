import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R1.H3.R1.H1: lifting the exponent at 2 in the
-- unitary balance equation.
-- Credit: @Salofe
-- The 2-adic valuation of the left side is the sum of the valuations of the factors
-- 1 + q ^ e_q and 1 + p (the factor 1 + 2 ^ a is odd); that of the right side is a + 1 (all
-- q and p are odd primes). For an odd base q: an even exponent 2k gives 1 + q ^ (2k) = 2 * odd,
-- and an odd exponent 2k + 1 gives 1 + q ^ (2k + 1) = (1 + q) * c with c odd (induction on k).
-- The odd part: 1 + 2 ^ a is odd, hence coprime to 2 ^ (a + 1), and divides the odd part.

namespace OMA.Helpers

lemma e1052h3r1_fac2_odd {c : ℕ} (hc : Odd c) : c.factorization 2 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr h)

lemma e1052h3r1_fac2_prime_pow {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (k : ℕ) :
    (q ^ k).factorization 2 = 0 :=
  e1052h3r1_fac2_odd ((hq.odd_of_ne_two h2).pow)

lemma e1052h3r1_even_exp {q e : ℕ} (hq : Odd q) (he : Even e) :
    (1 + q ^ e).factorization 2 = 1 := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨u, hu⟩ := (hq.pow : Odd (q ^ k))
  have h : 1 + q ^ (k + k) = 2 * (2 * u * u + 2 * u + 1) := by
    rw [pow_add, hu]
    ring
  have hodd : Odd (2 * u * u + 2 * u + 1) := ⟨u * u + u, by ring⟩
  rw [h, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self, e1052h3r1_fac2_odd hodd]

lemma e1052h3r1_odd_exp_aux (q : ℤ) (hq : Odd q) (k : ℕ) :
    ∃ c : ℤ, Odd c ∧ 1 + q ^ (2 * k + 1) = (1 + q) * c := by
  induction k with
  | zero => exact ⟨1, odd_one, by ring⟩
  | succ k ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨q ^ 2 * c - q + 1, ?_, ?_⟩
    · have h1 : Odd (q ^ 2 * c) := hq.pow.mul hc
      exact (h1.sub_odd hq).add_one
    · linear_combination q ^ 2 * h

lemma e1052h3r1_odd_exp {q e : ℕ} (hq : Odd q) (he : Odd e) :
    (1 + q ^ e).factorization 2 = (1 + q).factorization 2 := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨c, hc, h⟩ := e1052h3r1_odd_exp_aux (q : ℤ) ((Int.odd_coe_nat q).mpr hq) k
  have hpos : 0 < c := by
    by_contra hneg
    push Not at hneg
    have h1 : (1 + (q : ℤ)) * c ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    have h2 : (0 : ℤ) < 1 + (q : ℤ) ^ (2 * k + 1) := by positivity
    linarith
  lift c to ℕ using hpos.le
  have hc' : Odd c := (Int.odd_coe_nat c).mp hc
  have h' : 1 + q ^ (2 * k + 1) = (1 + q) * c := by exact_mod_cast h
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc'
  rw [h', Nat.factorization_mul (by omega) hc0, Finsupp.add_apply, e1052h3r1_fac2_odd hc',
    add_zero]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R1.H1 := by
  intro n hn S R h4 ha3 hbal
  have hRm : ∀ q ∈ R, q.Prime ∧ q ≠ 2 := fun q hq => by
    have h := Finset.mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors h.1, h.2.1⟩
  have hSm : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp => by
    have h := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors h.1, h.2.1⟩
  set a := n.factorization 2 with ha
  have hAodd : Odd (1 + 2 ^ a) := (Nat.even_pow.mpr ⟨even_two, by omega⟩).one_add
  have hA : 1 + 2 ^ a ≠ 0 := by positivity
  have hPR : ∏ q ∈ R, (1 + q ^ n.factorization q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have hPS : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hQR : ∏ q ∈ R, q ^ n.factorization q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq => pow_ne_zero _ (hRm q hq).1.ne_zero)
  have hQS : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hSm p hp).1.ne_zero)
  have h2a : (2 : ℕ) ^ (a + 1) ≠ 0 := by positivity
  have hL : ((1 + 2 ^ a) * (∏ q ∈ R, (1 + q ^ n.factorization q)) *
      (∏ p ∈ S, (1 + p))).factorization 2 =
      (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) +
        ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_mul (mul_ne_zero hA hPR) hPS, Nat.factorization_mul hA hPR,
      Nat.factorization_prod (fun q _ => by omega), Nat.factorization_prod (fun p _ => by omega)]
    simp only [Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [e1052h3r1_fac2_odd hAodd, zero_add]
  have hRt : (2 ^ (a + 1) * (∏ q ∈ R, q ^ n.factorization q) *
      (∏ p ∈ S, p)).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (mul_ne_zero h2a hQR) hQS, Nat.factorization_mul h2a hQR,
      Nat.factorization_prod (fun q hq => pow_ne_zero _ (hRm q hq).1.ne_zero),
      Nat.factorization_prod (fun p hp => (hSm p hp).1.ne_zero)]
    simp only [Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_eq_zero (fun q hq => e1052h3r1_fac2_prime_pow (hRm q hq).1 (hRm q hq).2 _),
      Finset.sum_eq_zero (fun p hp => by
        simpa using e1052h3r1_fac2_prime_pow (hSm p hp).1 (hSm p hp).2 1)]
    rw [add_zero, add_zero, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hL.symm.trans ((congrArg (fun x => x.factorization 2) hbal).trans hRt)
    omega
  · intro q hq he
    exact e1052h3r1_even_exp ((hRm q hq).1.odd_of_ne_two (hRm q hq).2) he
  · intro q hq he
    exact e1052h3r1_odd_exp ((hRm q hq).1.odd_of_ne_two (hRm q hq).2) he
  · have hcop : Nat.Coprime (1 + 2 ^ a) (2 ^ (a + 1)) :=
      Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hAodd)
    have hd : (1 + 2 ^ a) ∣ 2 ^ (a + 1) *
        ((∏ q ∈ R, q ^ n.factorization q) * ∏ p ∈ S, p) := by
      rw [← mul_assoc, ← hbal, mul_assoc]
      exact dvd_mul_right _ _
    exact hcop.dvd_of_dvd_mul_left hd
