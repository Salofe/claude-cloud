import OMAStatements.S_mo_402357

namespace OMA.Helpers

theorem mo402357_pair (n q r : ℕ) (hn : 0 < n)
    (hmap : ∀ d ∈ n.divisors, d % q = r → (n / d) % q ≠ r)
    (hmap2 : ∀ d ∈ n.divisors, d % q ≠ r → (n / d) % q = r)
    (hsum : ∀ d ∈ n.divisors, d % q = r → q ∣ d + n / d) :
    q ∣ ∑ d ∈ n.divisors, d := by
  rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d % q = r)]
  have hswap : ∑ d ∈ n.divisors.filter (fun d => ¬ d % q = r), d =
      ∑ d ∈ n.divisors.filter (fun d => d % q = r), n / d := by
    refine Finset.sum_nbij' (fun d => n / d) (fun d => n / d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter] at hd ⊢
      refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd.1), hn.ne'⟩,
        hmap2 d hd.1 hd.2⟩
    · intro d hd
      simp only [Finset.mem_filter] at hd ⊢
      refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd.1), hn.ne'⟩,
        hmap d hd.1 hd.2⟩
    · intro d hd
      simp only [Finset.mem_filter] at hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd.1) hn.ne'
    · intro d hd
      simp only [Finset.mem_filter] at hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd.1) hn.ne'
    · intro d hd
      simp only [Finset.mem_filter] at hd
      exact (Nat.div_div_self (Nat.dvd_of_mem_divisors hd.1) hn.ne').symm
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun d hd => ?_
  simp only [Finset.mem_filter] at hd
  exact hsum d hd.1 hd.2

theorem mo402357_mod (n d q : ℕ) (hd : d ∣ n) : n % q = (d % q) * ((n / d) % q) % q := by
  conv_lhs => rw [← Nat.mul_div_cancel' hd]
  exact Nat.mul_mod _ _ _

theorem mo402357_part1 (p k : ℕ) (hp : p.Prime) : ¬ Nat.Perfect (p ^ k) := by
  intro h
  have h1 := h.1
  rw [Nat.sum_properDivisors_prime_nsmul hp] at h1
  have := Nat.geomSum_lt hp.two_le (s := Finset.range k) (n := k)
    (fun j hj => Finset.mem_range.mp hj)
  omega

theorem mo402357_part2 (n : ℕ) (h : Nat.Perfect n) : ¬ n ≡ 3 [MOD 4] := by
  intro hm
  unfold Nat.ModEq at hm
  have hn := h.2
  have hs := (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp h
  have key : 4 ∣ ∑ d ∈ n.divisors, d := by
    apply mo402357_pair n 4 1 hn
    · intro d hd h1
      have := mo402357_mod n d 4 (Nat.dvd_of_mem_divisors hd)
      rw [h1] at this
      omega
    · intro d hd h1
      have := mo402357_mod n d 4 (Nat.dvd_of_mem_divisors hd)
      have hx : (n / d) % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have hy : d % 4 < 4 := Nat.mod_lt _ (by norm_num)
      interval_cases hd4 : d % 4 <;> interval_cases hn4 : (n / d) % 4 <;> omega
    · intro d hd h1
      have := mo402357_mod n d 4 (Nat.dvd_of_mem_divisors hd)
      rw [h1] at this
      omega
  omega

theorem mo402357_part3 (n : ℕ) (h : Nat.Perfect n) : ¬ n ≡ 2 [MOD 3] := by
  intro hm
  unfold Nat.ModEq at hm
  have hn := h.2
  have hs := (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp h
  have key : 3 ∣ ∑ d ∈ n.divisors, d := by
    apply mo402357_pair n 3 1 hn
    · intro d hd h1
      have := mo402357_mod n d 3 (Nat.dvd_of_mem_divisors hd)
      rw [h1] at this
      omega
    · intro d hd h1
      have := mo402357_mod n d 3 (Nat.dvd_of_mem_divisors hd)
      have hx : (n / d) % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have hy : d % 3 < 3 := Nat.mod_lt _ (by norm_num)
      interval_cases hd3 : d % 3 <;> interval_cases hn3 : (n / d) % 3 <;> omega
    · intro d hd h1
      have := mo402357_mod n d 3 (Nat.dvd_of_mem_divisors hd)
      rw [h1] at this
      omega
  omega

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_402357.main :=
  ⟨OMA.Helpers.mo402357_part1, OMA.Helpers.mo402357_part2, OMA.Helpers.mo402357_part3⟩
