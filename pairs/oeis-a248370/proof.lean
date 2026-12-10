import OMAStatements.S_oeis_a248370

namespace OMA.Helpers

open OMA.S_oeis_a248370

theorem a248370_odd {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) : q % 2 = 1 := by
  rcases Nat.even_or_odd q with he | ho
  · exact absurd (hq.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp he)) (by omega)
  · exact Nat.odd_iff.mp ho

theorem a248370_prime (a : ℕ → ℕ) (h : IsA248370 a) : ∀ n, 1 ≤ n → (a n).Prime ∧ 3 ≤ a n := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; rw [h.2.1]; exact ⟨by norm_num, le_refl _⟩
    · have hl := (h.2.2 n hpos).1
      have := (ih hpos).2
      exact ⟨hl.1, by have := hl.2.1; omega⟩

theorem a248370_main (a : ℕ → ℕ) (h : IsA248370 a) (n : ℕ) :
    ((a n + 2).Prime → a (n + 1) = a n + 2) ∧
    (¬ (a n + 2).Prime → a (n + 1) > 2 * a n) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    rw [h.1, h.2.1]
    exact ⟨fun _ => rfl, fun hn => absurd (by norm_num) hn⟩
  obtain ⟨hq, hq3⟩ := a248370_prime a h n hpos
  have hl := h.2.2 n hpos
  set q := a n with hqdef
  have hqo := a248370_odd hq hq3
  obtain ⟨hp, hqp, hr⟩ := hl.1
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · have hmem : q + 2 ∈ {p : ℕ | p.Prime ∧ q < p ∧ (p % q).Prime} := by
      refine ⟨h2, by omega, ?_⟩
      rw [show (q + 2) % q = 2 by
        rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)]
      norm_num
    have hle := hl.2 hmem
    rcases (show a (n + 1) = q + 1 ∨ a (n + 1) = q + 2 by omega) with e | e
    · rw [e, show (q + 1) % q = 1 by
        rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)] at hr
      exact absurd hr Nat.not_prime_one
    · exact e
  · by_contra hle
    push Not at hle
    set p := a (n + 1)
    rcases (show p = 2 * q ∨ p < 2 * q by omega) with e | e
    · rw [e] at hp
      have := hp.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 q)
      omega
    · have hpo := a248370_odd hp (by omega)
      have hmod : p % q = p - q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hr
      have hev : 2 ∣ p - q := by omega
      have := hr.eq_one_or_self_of_dvd 2 hev
      have hpq : p = q + 2 := by omega
      exact h2 (hpq ▸ hp)

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a248370.main := by
  intro a h n
  exact OMA.Helpers.a248370_main a h n
