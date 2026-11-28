import Mathlib

-- Witness n = 150000012801725273140271626. By Kummer the exponent of a prime p in C(2n, n) is the number of j with
-- p ^ j <= 2 * (n % p ^ j). The product P of the shifted factors is factored completely; for each prime q
-- of the list, q ^ (e + 1) does not divide P and e explicit carry positions are given.
-- Large primes are certified by the Lucas test (a primitive root and the factorization of q - 1),
-- with modular powers computed by a small binary-exponentiation function evaluated in the kernel.

namespace OMA.Helpers

lemma kummer396_carries (p n : ℕ) (hp : p.Prime) :
    padicValNat p ((2 * n).choose n) =
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hlog : Nat.log p (2 * n) < 2 * n + 1 :=
    lt_of_le_of_lt (Nat.log_le_self p (2 * n)) (Nat.lt_succ_self _)
  rw [padicValNat_choose (by omega : n ≤ 2 * n) hlog]
  have h2 : 2 * n - n = n := by omega
  congr 1
  apply Finset.filter_congr
  intro j _
  rw [h2, two_mul]

lemma erdos396_carry_cert (p e P n : ℕ) (hp : p.Prime) (hP : P ≠ 0) (hnd : ¬ p ^ (e + 1) ∣ P)
    (ts : Finset ℕ) (hcard : ts.card = e)
    (hts : ∀ t ∈ ts, 1 ≤ t ∧ t < 2 * n + 1 ∧ p ^ t ≤ 2 * (n % p ^ t)) :
    padicValNat p P ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  have := Fact.mk hp
  have h1 : padicValNat p P ≤ e := by
    by_contra h
    exact hnd ((padicValNat_dvd_iff_le hP).mpr (by omega))
  have h2 : ts ⊆ (Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j) := by
    intro t ht
    obtain ⟨a, b, c⟩ := hts t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨a, b⟩, c⟩
  calc padicValNat p P ≤ e := h1
    _ = ts.card := hcard.symm
    _ ≤ _ := Finset.card_le_card h2

-- Binary modular exponentiation with fuel: erdos396_pm m a f e = a ^ e % m when e < 2 ^ f.
def erdos396_pm (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e => if e = 0 then 1 % m else
      ((erdos396_pm m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m

lemma erdos396_pm_eq (m a : ℕ) : ∀ f e : ℕ, e < 2 ^ f → erdos396_pm m a f e = a ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [erdos396_pm]
  | succ f ih =>
    intro e he
    have he2 : e / 2 < 2 ^ f := by
      have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      omega
    by_cases h0 : e = 0
    · subst h0
      simp [erdos396_pm]
    · have hstep : erdos396_pm m a (f + 1) e =
          ((erdos396_pm m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m := by
        simp [erdos396_pm, h0]
      rw [hstep, ih _ he2, ← Nat.pow_mod]
      by_cases h1 : e % 2 = 1
      · have hk : e = 2 * (e / 2) + 1 := by omega
        rw [if_pos h1, Nat.mod_mul_mod]
        conv_rhs => rw [hk, pow_succ, pow_mul']
      · have hk : e = 2 * (e / 2) := by omega
        rw [if_neg h1, mul_one, Nat.mod_mod]
        conv_rhs => rw [hk, pow_mul']

lemma erdos396_lucas (p a : ℕ) (hp1 : 1 < p) (hp2 : p - 1 < 2 ^ 64)
    (ha : erdos396_pm p a 64 (p - 1) = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → erdos396_pm p a 64 ((p - 1) / q) ≠ 1) : p.Prime := by
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp1
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · have h : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', ← erdos396_pm_eq p a 64 (p - 1) hp2, ha, h1]
    simpa using h
  · intro q hq hqd h
    apply hd q hq hqd
    have h3 : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff', h1] at h3
    rw [erdos396_pm_eq p a 64 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hp2), h3]

lemma erdos396_pr_2 : Nat.Prime 2 := by norm_num

lemma erdos396_pr_3 : Nat.Prime 3 := by norm_num

lemma erdos396_pr_5 : Nat.Prime 5 := by norm_num

lemma erdos396_pr_7 : Nat.Prime 7 := by norm_num

lemma erdos396_pr_11 : Nat.Prime 11 := by norm_num

lemma erdos396_pr_17 : Nat.Prime 17 := by norm_num

lemma erdos396_pr_37 : Nat.Prime 37 := by norm_num

lemma erdos396_pr_47 : Nat.Prime 47 := by norm_num

lemma erdos396_pr_61 : Nat.Prime 61 := by norm_num

lemma erdos396_pr_67 : Nat.Prime 67 := by norm_num

lemma erdos396_pr_127 : Nat.Prime 127 := by norm_num

lemma erdos396_pr_149 : Nat.Prime 149 := by norm_num

lemma erdos396_pr_263 : Nat.Prime 263 := by norm_num

lemma erdos396_pr_367 : Nat.Prime 367 := by norm_num

lemma erdos396_pr_379 : Nat.Prime 379 := by norm_num

lemma erdos396_pr_971 : Nat.Prime 971 := by norm_num

lemma erdos396_pr_2131 : Nat.Prime 2131 := by norm_num

lemma erdos396_pr_7069 : Nat.Prime 7069 := by norm_num

lemma erdos396_pr_8069 : Nat.Prime 8069 := by norm_num

lemma erdos396_pr_23209 : Nat.Prime 23209 := by norm_num

lemma erdos396_pr_978997 : Nat.Prime 978997 := by norm_num

lemma erdos396_pr_1132721 : Nat.Prime 1132721 := by norm_num

lemma erdos396_pr_1201183 : Nat.Prime 1201183 := by norm_num

lemma erdos396_pr_2055829 : Nat.Prime 2055829 := by norm_num

lemma erdos396_pr_3981407 : Nat.Prime 3981407 := by norm_num

lemma erdos396_pr_4023737 : Nat.Prime 4023737 := by norm_num

lemma erdos396_pr_10177969 : Nat.Prime 10177969 := by norm_num

lemma erdos396_pr_647 : Nat.Prime 647 := by norm_num

lemma erdos396_pr_29279339 : Nat.Prime 29279339 := by
  refine erdos396_lucas 29279339 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 29279339 - 1 = 2 ^ 1 * (11 ^ 3 * (17 ^ 1 * (647 ^ 1))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_11).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_17).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_647).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_1276817 : Nat.Prime 1276817 := by norm_num

lemma erdos396_pr_30643609 : Nat.Prime 30643609 := by
  refine erdos396_lucas 30643609 7 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 30643609 - 1 = 2 ^ 3 * (3 ^ 1 * (1276817 ^ 1)) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_1276817).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_29 : Nat.Prime 29 := by norm_num

lemma erdos396_pr_43 : Nat.Prime 43 := by norm_num

lemma erdos396_pr_293 : Nat.Prime 293 := by norm_num

lemma erdos396_pr_40921553 : Nat.Prime 40921553 := by
  refine erdos396_lucas 40921553 5 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 40921553 - 1 = 2 ^ 4 * (7 ^ 1 * (29 ^ 1 * (43 ^ 1 * (293 ^ 1)))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_7).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_29).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_43).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_293).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_571 : Nat.Prime 571 := by norm_num

lemma erdos396_pr_3461 : Nat.Prime 3461 := by norm_num

lemma erdos396_pr_142288633 : Nat.Prime 142288633 := by
  refine erdos396_lucas 142288633 5 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 142288633 - 1 = 2 ^ 3 * (3 ^ 2 * (571 ^ 1 * (3461 ^ 1))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_571).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3461).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_1422886331 : Nat.Prime 1422886331 := by
  refine erdos396_lucas 1422886331 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 1422886331 - 1 = 2 ^ 1 * (5 ^ 1 * (142288633 ^ 1)) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_5).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_142288633).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_269 : Nat.Prime 269 := by norm_num

lemma erdos396_pr_62639 : Nat.Prime 62639 := by norm_num

lemma erdos396_pr_1617589537 : Nat.Prime 1617589537 := by
  refine erdos396_lucas 1617589537 5 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 1617589537 - 1 = 2 ^ 5 * (3 ^ 1 * (269 ^ 1 * (62639 ^ 1))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_269).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_62639).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_6470358149 : Nat.Prime 6470358149 := by
  refine erdos396_lucas 6470358149 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 6470358149 - 1 = 2 ^ 2 * (1617589537 ^ 1) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_1617589537).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_3565571 : Nat.Prime 3565571 := by norm_num

lemma erdos396_pr_81081084541 : Nat.Prime 81081084541 := by
  refine erdos396_lucas 81081084541 6 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 81081084541 - 1 = 2 ^ 2 * (3 ^ 1 * (5 ^ 1 * (379 ^ 1 * (3565571 ^ 1)))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_5).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_379).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3565571).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_13 : Nat.Prime 13 := by norm_num

lemma erdos396_pr_10193 : Nat.Prime 10193 := by norm_num

lemma erdos396_pr_29722789 : Nat.Prime 29722789 := by
  refine erdos396_lucas 29722789 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 29722789 - 1 = 2 ^ 2 * (3 ^ 6 * (10193 ^ 1)) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_10193).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_125192387269 : Nat.Prime 125192387269 := by
  refine erdos396_lucas 125192387269 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 125192387269 - 1 = 2 ^ 2 * (3 ^ 4 * (13 ^ 1 * (29722789 ^ 1))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_13).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_29722789).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_31 : Nat.Prime 31 := by norm_num

lemma erdos396_pr_710261 : Nat.Prime 710261 := by norm_num

lemma erdos396_pr_6679 : Nat.Prime 6679 := by norm_num

lemma erdos396_pr_9487666439 : Nat.Prime 9487666439 := by
  refine erdos396_lucas 9487666439 11 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 9487666439 - 1 = 2 ^ 1 * (6679 ^ 1 * (710261 ^ 1)) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_6679).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_710261).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_588235319219 : Nat.Prime 588235319219 := by
  refine erdos396_lucas 588235319219 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 588235319219 - 1 = 2 ^ 1 * (31 ^ 1 * (9487666439 ^ 1)) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_31).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_9487666439).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_131 : Nat.Prime 131 := by norm_num

lemma erdos396_pr_135887 : Nat.Prime 135887 := by norm_num

lemma erdos396_pr_3511 : Nat.Prime 3511 := by norm_num

lemma erdos396_pr_1875000080011 : Nat.Prime 1875000080011 := by
  refine erdos396_lucas 1875000080011 11 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 1875000080011 - 1 = 2 ^ 1 * (3 ^ 1 * (5 ^ 1 * (131 ^ 1 * (3511 ^ 1 * (135887 ^ 1))))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_5).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_131).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3511).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_135887).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_73 : Nat.Prime 73 := by norm_num

lemma erdos396_pr_191071 : Nat.Prime 191071 := by norm_num

lemma erdos396_pr_36125793971 : Nat.Prime 36125793971 := by
  refine erdos396_lucas 36125793971 7 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 36125793971 - 1 = 2 ^ 1 * (5 ^ 1 * (7 ^ 1 * (37 ^ 1 * (73 ^ 1 * (191071 ^ 1))))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_5).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_7).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_37).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_73).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_191071).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_4407346864463 : Nat.Prime 4407346864463 := by
  refine erdos396_lucas 4407346864463 5 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 4407346864463 - 1 = 2 ^ 1 * (61 ^ 1 * (36125793971 ^ 1)) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_61).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_36125793971).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_5000000213363 : Nat.Prime 5000000213363 := by
  refine erdos396_lucas 5000000213363 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 5000000213363 - 1 = 2 ^ 1 * (7 ^ 1 * (11 ^ 1 * (8069 ^ 1 * (4023737 ^ 1)))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_7).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_11).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_8069).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_4023737).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_353 : Nat.Prime 353 := by norm_num

lemma erdos396_pr_659 : Nat.Prime 659 := by norm_num

lemma erdos396_pr_853 : Nat.Prime 853 := by norm_num

lemma erdos396_pr_173135117 : Nat.Prime 173135117 := by
  refine erdos396_lucas 173135117 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 173135117 - 1 = 2 ^ 2 * (7 ^ 1 * (11 ^ 1 * (659 ^ 1 * (853 ^ 1)))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_7).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_11).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_659).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_853).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_5500502667091 : Nat.Prime 5500502667091 := by
  refine erdos396_lucas 5500502667091 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 5500502667091 - 1 = 2 ^ 1 * (3 ^ 2 * (5 ^ 1 * (353 ^ 1 * (173135117 ^ 1)))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_5).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_353).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_173135117).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_509 : Nat.Prime 509 := by norm_num

lemma erdos396_pr_3389 : Nat.Prime 3389 := by norm_num

lemma erdos396_pr_73189 : Nat.Prime 73189 := by norm_num

lemma erdos396_pr_496075043 : Nat.Prime 496075043 := by
  refine erdos396_lucas 496075043 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 496075043 - 1 = 2 ^ 1 * (3389 ^ 1 * (73189 ^ 1)) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3389).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_73189).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_13635118631899 : Nat.Prime 13635118631899 := by
  refine erdos396_lucas 13635118631899 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 13635118631899 - 1 = 2 ^ 1 * (3 ^ 3 * (509 ^ 1 * (496075043 ^ 1))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_509).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_496075043).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_val_0 : padicValNat 2 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 2 ^ j ≤ 2 * (150000012801725273140271626 % 2 ^ j)).card :=
  erdos396_carry_cert 2 8 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_2 (by norm_num) (by decide +kernel)
    {2, 4, 10, 12, 13, 16, 18, 20} (by decide) (by decide +kernel)

lemma erdos396_val_1 : padicValNat 3 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 3 ^ j ≤ 2 * (150000012801725273140271626 % 3 ^ j)).card :=
  erdos396_carry_cert 3 5 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_3 (by norm_num) (by decide +kernel)
    {8, 9, 15, 16, 18} (by decide) (by decide +kernel)

lemma erdos396_val_2 : padicValNat 5 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 5 ^ j ≤ 2 * (150000012801725273140271626 % 5 ^ j)).card :=
  erdos396_carry_cert 5 4 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_5 (by norm_num) (by decide +kernel)
    {4, 5, 9, 10} (by decide) (by decide +kernel)

lemma erdos396_val_3 : padicValNat 7 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 7 ^ j ≤ 2 * (150000012801725273140271626 % 7 ^ j)).card :=
  erdos396_carry_cert 7 2 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_7 (by norm_num) (by decide +kernel)
    {2, 4} (by decide) (by decide +kernel)

lemma erdos396_val_4 : padicValNat 11 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 11 ^ j ≤ 2 * (150000012801725273140271626 % 11 ^ j)).card :=
  erdos396_carry_cert 11 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_11 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_5 : padicValNat 17 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 17 ^ j ≤ 2 * (150000012801725273140271626 % 17 ^ j)).card :=
  erdos396_carry_cert 17 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_17 (by norm_num) (by decide +kernel)
    {5} (by decide) (by decide +kernel)

lemma erdos396_val_6 : padicValNat 37 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 37 ^ j ≤ 2 * (150000012801725273140271626 % 37 ^ j)).card :=
  erdos396_carry_cert 37 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_37 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_7 : padicValNat 47 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 47 ^ j ≤ 2 * (150000012801725273140271626 % 47 ^ j)).card :=
  erdos396_carry_cert 47 2 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_47 (by norm_num) (by decide +kernel)
    {10, 11} (by decide) (by decide +kernel)

lemma erdos396_val_8 : padicValNat 61 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 61 ^ j ≤ 2 * (150000012801725273140271626 % 61 ^ j)).card :=
  erdos396_carry_cert 61 2 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_61 (by norm_num) (by decide +kernel)
    {6, 7} (by decide) (by decide +kernel)

lemma erdos396_val_9 : padicValNat 67 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 67 ^ j ≤ 2 * (150000012801725273140271626 % 67 ^ j)).card :=
  erdos396_carry_cert 67 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_67 (by norm_num) (by decide +kernel)
    {4} (by decide) (by decide +kernel)

lemma erdos396_val_10 : padicValNat 127 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 127 ^ j ≤ 2 * (150000012801725273140271626 % 127 ^ j)).card :=
  erdos396_carry_cert 127 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_127 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_11 : padicValNat 149 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 149 ^ j ≤ 2 * (150000012801725273140271626 % 149 ^ j)).card :=
  erdos396_carry_cert 149 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_149 (by norm_num) (by decide +kernel)
    {4} (by decide) (by decide +kernel)

lemma erdos396_val_12 : padicValNat 263 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 263 ^ j ≤ 2 * (150000012801725273140271626 % 263 ^ j)).card :=
  erdos396_carry_cert 263 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_263 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_13 : padicValNat 367 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 367 ^ j ≤ 2 * (150000012801725273140271626 % 367 ^ j)).card :=
  erdos396_carry_cert 367 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_367 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_14 : padicValNat 379 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 379 ^ j ≤ 2 * (150000012801725273140271626 % 379 ^ j)).card :=
  erdos396_carry_cert 379 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_379 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_15 : padicValNat 971 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 971 ^ j ≤ 2 * (150000012801725273140271626 % 971 ^ j)).card :=
  erdos396_carry_cert 971 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_971 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_16 : padicValNat 2131 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 2131 ^ j ≤ 2 * (150000012801725273140271626 % 2131 ^ j)).card :=
  erdos396_carry_cert 2131 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_2131 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_17 : padicValNat 7069 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 7069 ^ j ≤ 2 * (150000012801725273140271626 % 7069 ^ j)).card :=
  erdos396_carry_cert 7069 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_7069 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_18 : padicValNat 8069 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 8069 ^ j ≤ 2 * (150000012801725273140271626 % 8069 ^ j)).card :=
  erdos396_carry_cert 8069 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_8069 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_19 : padicValNat 23209 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 23209 ^ j ≤ 2 * (150000012801725273140271626 % 23209 ^ j)).card :=
  erdos396_carry_cert 23209 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_23209 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_20 : padicValNat 978997 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 978997 ^ j ≤ 2 * (150000012801725273140271626 % 978997 ^ j)).card :=
  erdos396_carry_cert 978997 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_978997 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_21 : padicValNat 1132721 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 1132721 ^ j ≤ 2 * (150000012801725273140271626 % 1132721 ^ j)).card :=
  erdos396_carry_cert 1132721 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_1132721 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_22 : padicValNat 1201183 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 1201183 ^ j ≤ 2 * (150000012801725273140271626 % 1201183 ^ j)).card :=
  erdos396_carry_cert 1201183 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_1201183 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_23 : padicValNat 2055829 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 2055829 ^ j ≤ 2 * (150000012801725273140271626 % 2055829 ^ j)).card :=
  erdos396_carry_cert 2055829 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_2055829 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_24 : padicValNat 3981407 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 3981407 ^ j ≤ 2 * (150000012801725273140271626 % 3981407 ^ j)).card :=
  erdos396_carry_cert 3981407 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_3981407 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_25 : padicValNat 4023737 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 4023737 ^ j ≤ 2 * (150000012801725273140271626 % 4023737 ^ j)).card :=
  erdos396_carry_cert 4023737 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_4023737 (by norm_num) (by decide +kernel)
    {4} (by decide) (by decide +kernel)

lemma erdos396_val_26 : padicValNat 10177969 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 10177969 ^ j ≤ 2 * (150000012801725273140271626 % 10177969 ^ j)).card :=
  erdos396_carry_cert 10177969 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_10177969 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_27 : padicValNat 29279339 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 29279339 ^ j ≤ 2 * (150000012801725273140271626 % 29279339 ^ j)).card :=
  erdos396_carry_cert 29279339 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_29279339 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_28 : padicValNat 30643609 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 30643609 ^ j ≤ 2 * (150000012801725273140271626 % 30643609 ^ j)).card :=
  erdos396_carry_cert 30643609 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_30643609 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_29 : padicValNat 40921553 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 40921553 ^ j ≤ 2 * (150000012801725273140271626 % 40921553 ^ j)).card :=
  erdos396_carry_cert 40921553 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_40921553 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_30 : padicValNat 1422886331 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 1422886331 ^ j ≤ 2 * (150000012801725273140271626 % 1422886331 ^ j)).card :=
  erdos396_carry_cert 1422886331 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_1422886331 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_31 : padicValNat 6470358149 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 6470358149 ^ j ≤ 2 * (150000012801725273140271626 % 6470358149 ^ j)).card :=
  erdos396_carry_cert 6470358149 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_6470358149 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_32 : padicValNat 81081084541 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 81081084541 ^ j ≤ 2 * (150000012801725273140271626 % 81081084541 ^ j)).card :=
  erdos396_carry_cert 81081084541 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_81081084541 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_33 : padicValNat 125192387269 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 125192387269 ^ j ≤ 2 * (150000012801725273140271626 % 125192387269 ^ j)).card :=
  erdos396_carry_cert 125192387269 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_125192387269 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_34 : padicValNat 588235319219 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 588235319219 ^ j ≤ 2 * (150000012801725273140271626 % 588235319219 ^ j)).card :=
  erdos396_carry_cert 588235319219 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_588235319219 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_35 : padicValNat 1875000080011 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 1875000080011 ^ j ≤ 2 * (150000012801725273140271626 % 1875000080011 ^ j)).card :=
  erdos396_carry_cert 1875000080011 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_1875000080011 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_36 : padicValNat 4407346864463 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 4407346864463 ^ j ≤ 2 * (150000012801725273140271626 % 4407346864463 ^ j)).card :=
  erdos396_carry_cert 4407346864463 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_4407346864463 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_37 : padicValNat 5000000213363 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 5000000213363 ^ j ≤ 2 * (150000012801725273140271626 % 5000000213363 ^ j)).card :=
  erdos396_carry_cert 5000000213363 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_5000000213363 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_38 : padicValNat 5500502667091 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 5500502667091 ^ j ≤ 2 * (150000012801725273140271626 % 5500502667091 ^ j)).card :=
  erdos396_carry_cert 5500502667091 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_5500502667091 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_39 : padicValNat 13635118631899 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 ≤
    ((Finset.Ico 1 (2 * 150000012801725273140271626 + 1)).filter fun j => 13635118631899 ^ j ≤ 2 * (150000012801725273140271626 % 13635118631899 ^ j)).card :=
  erdos396_carry_cert 13635118631899 1 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 150000012801725273140271626 erdos396_pr_13635118631899 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_prod : ∏ i ∈ Finset.range 9, (150000012801725273140271626 - i) = 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

lemma erdos396_fac : (38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000 : ℕ) = 2 ^ 8 * (3 ^ 5 * (5 ^ 4 * (7 ^ 2 * (11 ^ 1 * (17 ^ 1 * (37 ^ 1 * (47 ^ 2 * (61 ^ 2 * (67 ^ 1 * (127 ^ 1 * (149 ^ 1 * (263 ^ 1 * (367 ^ 1 * (379 ^ 1 * (971 ^ 1 * (2131 ^ 1 * (7069 ^ 1 * (8069 ^ 1 * (23209 ^ 1 * (978997 ^ 1 * (1132721 ^ 1 * (1201183 ^ 1 * (2055829 ^ 1 * (3981407 ^ 1 * (4023737 ^ 1 * (10177969 ^ 1 * (29279339 ^ 1 * (30643609 ^ 1 * (40921553 ^ 1 * (1422886331 ^ 1 * (6470358149 ^ 1 * (81081084541 ^ 1 * (125192387269 ^ 1 * (588235319219 ^ 1 * (1875000080011 ^ 1 * (4407346864463 ^ 1 * (5000000213363 ^ 1 * (5500502667091 ^ 1 * (13635118631899 ^ 1))))))))))))))))))))))))))))))))))))))) := by
  decide +kernel

lemma erdos396_main : Nat.descFactorial 150000012801725273140271626 9 ∣ Nat.centralBinom 150000012801725273140271626 := by
  have hne : ∀ i ∈ Finset.range 9, (150000012801725273140271626 : ℕ) - i ≠ 0 := by
    intro i hi
    have := Finset.mem_range.mp hi
    omega
  have hprod : (∏ i ∈ Finset.range 9, (150000012801725273140271626 - i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  have hch : (2 * 150000012801725273140271626).choose 150000012801725273140271626 ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [Nat.descFactorial_eq_prod_range, Nat.centralBinom_eq_two_mul_choose]
  rw [← Nat.factorization_prime_le_iff_dvd hprod hch]
  intro p hp
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, kummer396_carries p 150000012801725273140271626 hp, erdos396_prod]
  by_cases hd : p ∣ 38443388903489598135964382375194576595232529136851852624961079013194675328253486908663557955835638782500662370397357076278092263930713747142682584563661636664332829584223422744009931338206002457599613200270358518642219801690010257760000
  · rw [erdos396_fac] at hd
    simp only [hp.dvd_mul] at hd
    rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_2).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_0
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_3).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_1
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_5).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_2
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_7).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_3
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_11).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_4
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_17).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_5
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_37).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_6
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_47).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_7
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_61).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_8
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_67).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_9
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_127).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_10
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_149).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_11
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_263).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_12
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_367).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_13
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_379).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_14
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_971).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_15
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_2131).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_16
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_7069).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_17
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_8069).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_18
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_23209).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_19
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_978997).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_20
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_1132721).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_21
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_1201183).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_22
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_2055829).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_23
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_3981407).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_24
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_4023737).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_25
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_10177969).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_26
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_29279339).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_27
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_30643609).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_28
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_40921553).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_29
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_1422886331).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_30
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_6470358149).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_31
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_81081084541).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_32
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_125192387269).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_33
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_588235319219).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_34
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_1875000080011).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_35
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_4407346864463).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_36
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_5000000213363).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_37
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_5500502667091).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_38
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_13635118631899).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_39
  · rw [padicValNat.eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

end OMA.Helpers

theorem erdos396_test : ∃ n : ℕ, Nat.descFactorial n 9 ∣ Nat.centralBinom n :=
  ⟨150000012801725273140271626, OMA.Helpers.erdos396_main⟩
