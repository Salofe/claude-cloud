import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R3.H3.R1.H1: the solutions of the unitary perfect product
-- equation with at most three distinct prime factors are 6, 60 and 90.

namespace OMA.Helpers

theorem h3cls1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem h3cls1052_three (a b c : ℕ) (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (hcab : Nat.Coprime a b) (hcac : Nat.Coprime a c) (hcbc : Nat.Coprime b c)
    (h : (1 + a) * (1 + b) * (1 + c) = 2 * (a * b * c)) :
    a * b * c = 60 ∨ a * b * c = 90 := by
  have ha3 : a ≤ 3 := by
    by_contra hh
    rw [not_le] at hh
    nlinarith [
      Nat.mul_le_mul_right c hab.le, Nat.mul_le_mul_left a hbc.le, Nat.mul_le_mul_right c hh,
      Nat.mul_le_mul_right (b*c) hh]
  interval_cases a
  · have hb6 : b ≤ 6 := by
      by_contra hh
      rw [not_le] at hh
      nlinarith [Nat.mul_le_mul_right c hh, Nat.mul_le_mul_left b hbc.le]
    interval_cases b
    · omega
    · have : c = 15 := by omega
      subst this; norm_num at hcab
    · have : c = 9 := by omega
      subst this; norm_num
    · norm_num at hcab
  · have hb4 : b ≤ 4 := by
      by_contra hh
      rw [not_le] at hh
      nlinarith [Nat.mul_le_mul_right c hh, Nat.mul_le_mul_left b hbc.le]
    interval_cases b
    have : c = 5 := by omega
    subst this; norm_num

theorem h3cls1052_two (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : (1 + a) * (1 + b) = 2 * (a * b)) : a * b = 6 := by
  rcases Nat.lt_or_ge a 3 with h3 | h3
  · have : a = 2 := by omega
    subst this; omega
  rcases Nat.lt_or_ge b 3 with h4 | h4
  · have : b = 2 := by omega
    subst this; omega
  nlinarith [Nat.mul_le_mul h3 h4]

theorem h3cls1052_three_any (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hcab : Nat.Coprime a b) (hcac : Nat.Coprime a c) (hcbc : Nat.Coprime b c)
    (h : (1 + a) * (1 + b) * (1 + c) = 2 * (a * b * c)) :
    a * b * c = 60 ∨ a * b * c = 90 := by
  have hab : a ≠ b := by
    rintro rfl; rw [Nat.coprime_self] at hcab; omega
  have hac : a ≠ c := by
    rintro rfl; rw [Nat.coprime_self] at hcac; omega
  have hbc : b ≠ c := by
    rintro rfl; rw [Nat.coprime_self] at hcbc; omega
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hbc with h3 | h3
  · exact h3cls1052_three a b c ha h1 h3 hcab hcac hcbc h
  · have := h3cls1052_three a c b ha h2 h3 hcac hcab hcbc.symm (by linarith [h])
    rw [show a * b * c = a * c * b by ring]; exact this
  · omega
  · have := h3cls1052_three c a b hc h2 h1 hcac.symm hcbc.symm hcab (by linarith [h])
    rw [show a * b * c = c * a * b by ring]; exact this
  · have := h3cls1052_three b a c hb h1 h2 hcab.symm hcbc hcac (by linarith [h])
    rw [show a * b * c = b * a * c by ring]; exact this
  · omega
  · have := h3cls1052_three b c a hb h3 h2 hcbc hcab.symm hcac.symm (by linarith [h])
    rw [show a * b * c = b * c * a by ring]; exact this
  · have := h3cls1052_three c b a hc h3 h1 hcbc.symm hcac.symm hcab.symm (by linarith [h])
    rw [show a * b * c = c * b * a by ring]; exact this

theorem h3cls1052_part_ge (n p : ℕ) (hp : p ∈ n.primeFactors) : 2 ≤ p ^ n.factorization p := by
  have h1 := Nat.one_lt_pow (h3cls1052_fact_ne n p hp) (Nat.mem_primeFactors.1 hp).1.one_lt
  omega

theorem h3cls1052_part_cop (n p q : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hne : p ≠ q) : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
  Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.1 hp).1 (Nat.mem_primeFactors.1 hq).1 hne

theorem h3cls1052_main : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1.H1 := by
  intro n hpos hf hcard
  have hnp := Nat.prod_primeFactors_pow_factorization hpos.ne'
  interval_cases hk : n.primeFactors.card
  · rw [Finset.card_eq_zero] at hk
    rw [hk, Finset.prod_empty] at hf
    omega
  · obtain ⟨p, hP⟩ := Finset.card_eq_one.1 hk
    have hpP : p ∈ n.primeFactors := by rw [hP]; simp
    have h2 := h3cls1052_part_ge n p hpP
    rw [hP, Finset.prod_singleton] at hf
    rw [hP, Finset.prod_singleton] at hnp
    omega
  · obtain ⟨p, q, hpq, hP⟩ := Finset.card_eq_two.1 hk
    have hpP : p ∈ n.primeFactors := by rw [hP]; simp
    have hqP : q ∈ n.primeFactors := by rw [hP]; simp
    have h2 := h3cls1052_two _ _ (h3cls1052_part_ge n p hpP) (h3cls1052_part_ge n q hqP)
    rw [hP, Finset.prod_pair hpq] at hf hnp
    left
    rw [hnp]
    exact h2 (by rw [hf, ← hnp])
  · obtain ⟨p, q, r, hpq, hpr, hqr, hP⟩ := Finset.card_eq_three.1 hk
    have hpP : p ∈ n.primeFactors := by rw [hP]; simp
    have hqP : q ∈ n.primeFactors := by rw [hP]; simp
    have hrP : r ∈ n.primeFactors := by rw [hP]; simp
    have h3 := h3cls1052_three_any _ _ _ (h3cls1052_part_ge n p hpP) (h3cls1052_part_ge n q hqP)
      (h3cls1052_part_ge n r hrP) (h3cls1052_part_cop n p q hpP hqP hpq)
      (h3cls1052_part_cop n p r hpP hrP hpr) (h3cls1052_part_cop n q r hqP hrP hqr)
    have hnot : p ∉ ({q, r} : Finset ℕ) := by simp [hpq, hpr]
    rw [hP, Finset.prod_insert hnot, Finset.prod_pair hqr] at hf hnp
    right
    rw [hnp, ← mul_assoc]
    rw [← mul_assoc] at hnp
    rcases h3 (by rw [← mul_assoc] at hf; rw [hf, ← hnp]) with h | h
    · left; exact h
    · right; exact h

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1.H1 := OMA.Helpers.h3cls1052_main
