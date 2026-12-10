import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H1: Kummer's criterion read off the cofactor.
-- By Kummer (padicValNat_choose) p divides C(2n, n) iff some j >= 1 has p ^ j <= 2 * (n % p ^ j).
-- Write n = p * m + i with m = (n - i) / p and 2 i < p. For j = 1 the residue is i and carries
-- nothing; for j = t + 1 the residue is p * (m % p ^ t) + i, and the inequality holds iff
-- p ^ t <= 2 * (m % p ^ t).

namespace OMA.Helpers

lemma e396cf_carries (p n : ℕ) (hp : p.Prime) :
    padicValNat p ((2 * n).choose n) =
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hlog : Nat.log p (2 * n) < 2 * n + 1 :=
    lt_of_le_of_lt (Nat.log_le_self p (2 * n)) (Nat.lt_succ_self _)
  rw [padicValNat_choose (by omega : n ≤ 2 * n) hlog]
  have h2 : 2 * n - n = n := by omega
  congr 1
  apply Finset.filter_congr
  intro j _
  rw [h2, two_mul]

lemma e396cf_dvd_iff (p n : ℕ) (hp : p.Prime) :
    p ∣ n.centralBinom ↔ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hch : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [dvd_iff_padicValNat_ne_zero hch, Nat.centralBinom_eq_two_mul_choose,
    e396cf_carries p n hp]
  have hp1 : 1 < p := hp.one_lt
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    exact ⟨j, hj.1.1, hj.2⟩
  · rintro ⟨j, hj1, hj⟩
    apply Finset.card_ne_zero_of_mem (a := j)
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hj1, ?_⟩, hj⟩
    have hlt : j < p ^ j := Nat.lt_pow_self hp1
    have hml : n % p ^ j ≤ n := Nat.mod_le _ _
    omega

theorem e396cf_low (p i m : ℕ) (hp : 1 < p) (hi : 2 * i < p) :
    ¬ p ^ 1 ≤ 2 * ((p * m + i) % p ^ 1) := by
  rw [pow_one, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

theorem e396cf_high_mod (p i m t : ℕ) (hp : 1 < p) (hi : 2 * i < p) :
    (p * m + i) % p ^ (t + 1) = p * (m % p ^ t) + i := by
  have hpt : 0 < p ^ t := Nat.pow_pos (by omega)
  have hr : m % p ^ t < p ^ t := Nat.mod_lt _ hpt
  have hdm := Nat.div_add_mod m (p ^ t)
  have heq : p * m + i = p ^ (t + 1) * (m / p ^ t) + (p * (m % p ^ t) + i) := by
    rw [pow_succ]
    conv_lhs => rw [← hdm]
    ring
  rw [heq, Nat.mul_add_mod]
  apply Nat.mod_eq_of_lt
  rw [pow_succ]
  have h1 : m % p ^ t + 1 ≤ p ^ t := hr
  have h2 : p * (m % p ^ t + 1) ≤ p * p ^ t := Nat.mul_le_mul_left _ h1
  rw [mul_add, mul_one] at h2
  have h3 : p ^ t * p = p * p ^ t := mul_comm _ _
  omega

theorem e396cf_high_iff (p i m t : ℕ) (hp : 1 < p) (hi : 2 * i < p) :
    p ^ (t + 1) ≤ 2 * ((p * m + i) % p ^ (t + 1)) ↔ p ^ t ≤ 2 * (m % p ^ t) := by
  rw [e396cf_high_mod p i m t hp hi, pow_succ]
  have h4 : 2 * (p * (m % p ^ t) + i) = p * (2 * (m % p ^ t)) + 2 * i := by ring
  have h5 : p ^ t * p = p * p ^ t := mul_comm _ _
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h3 : p * (2 * (m % p ^ t) + 1) ≤ p * p ^ t := Nat.mul_le_mul_left _ hc
    rw [mul_add, mul_one] at h3
    omega
  · intro h
    have h3 : p * p ^ t ≤ p * (2 * (m % p ^ t)) := Nat.mul_le_mul_left _ h
    omega

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3.H1 := by
  intro p i n hp hi hin hd
  have hp1 : 1 < p := hp.one_lt
  have hn : n = p * ((n - i) / p) + i := by
    have := Nat.mul_div_cancel' hd
    omega
  rw [OMA.Helpers.e396cf_dvd_iff p n hp]
  generalize hm : (n - i) / p = m at hn ⊢
  subst hn
  constructor
  · rintro ⟨j, hj1, hj⟩
    obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
    rcases Nat.eq_zero_or_pos t with h0 | ht
    · subst h0
      exact absurd hj (OMA.Helpers.e396cf_low p i m hp1 hi)
    · exact ⟨t, ht, (OMA.Helpers.e396cf_high_iff p i m t hp1 hi).mp hj⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t + 1, by omega, (OMA.Helpers.e396cf_high_iff p i m t hp1 hi).mpr h⟩
