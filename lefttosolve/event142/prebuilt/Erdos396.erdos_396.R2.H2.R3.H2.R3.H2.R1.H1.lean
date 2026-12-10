import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1
import Mathlib

namespace OMA.Helpers

theorem e396tw_dsum (p n : ℕ) (hp : 1 < p) :
    (Nat.digits p n).sum = n % p + (Nat.digits p (n / p)).sum := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.digits_def' hp hn, List.sum_cons]

theorem e396tw_dsum_small (p x : ℕ) (hp : 1 < p) (hx : x < p) :
    (Nat.digits p x).sum = x := by
  rw [e396tw_dsum p x hp, Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx]
  simp

theorem e396tw_two_digit (n p : ℕ) (hp : p.Prime) (hr : 2 * (n % p) < p) (hn : n < p ^ 2) :
    ((Nat.digits p (2 * n)).sum < 2 * (Nat.digits p n).sum ↔ p ^ 2 ≤ 2 * n) := by
  have hp1 : 1 < p := hp.one_lt
  have hp0 : 0 < p := by omega
  have hpp : p ^ 2 = p * p := sq p
  have hdm : p * (n / p) + n % p = n := Nat.div_add_mod n p
  have ha : n / p < p := Nat.div_lt_of_lt_mul (by rw [← hpp]; exact hn)
  have hsn : (Nat.digits p n).sum = n % p + n / p := by
    rw [e396tw_dsum p n hp1, e396tw_dsum_small p (n / p) hp1 ha]
  have h2n : 2 * n = p * (2 * (n / p)) + 2 * (n % p) := by
    conv_lhs => rw [← hdm]
    ring
  have h2mod : (2 * n) % p = 2 * (n % p) := by
    rw [h2n, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have h2div : (2 * n) / p = 2 * (n / p) := by
    rw [h2n, Nat.mul_add_div hp0, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hs2n : (Nat.digits p (2 * n)).sum = 2 * (n % p) + (Nat.digits p (2 * (n / p))).sum := by
    rw [e396tw_dsum p (2 * n) hp1, h2mod, h2div]
  rw [hs2n, hsn, hpp]
  rcases lt_or_ge (2 * (n / p)) p with hlo | hhi
  · rw [e396tw_dsum_small p _ hp1 hlo]
    have hb : p * (2 * (n / p) + 1) ≤ p * p := Nat.mul_le_mul_left p (by omega)
    have he : p * (2 * (n / p) + 1) = p * (2 * (n / p)) + p := by ring
    constructor
    · intro h
      omega
    · intro h
      omega
  · have hq : 2 * (n / p) = p * 1 + (2 * (n / p) - p) := by omega
    have hlt : 2 * (n / p) - p < p := by omega
    have hmod2 : (2 * (n / p)) % p = 2 * (n / p) - p := by
      conv_lhs => rw [hq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hdiv2 : (2 * (n / p)) / p = 1 := by
      conv_lhs => rw [hq]
      rw [Nat.mul_add_div hp0, Nat.div_eq_of_lt hlt]
    have hs2a : (Nat.digits p (2 * (n / p))).sum = 2 * (n / p) - p + 1 := by
      rw [e396tw_dsum p _ hp1, hmod2, hdiv2, e396tw_dsum_small p 1 hp1 hp1]
    rw [hs2a]
    have hb : p * p ≤ p * (2 * (n / p)) := Nat.mul_le_mul_left p hhi
    constructor
    · intro _
      omega
    · intro _
      omega

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1.H1 :=
  fun n p hp hr hn => OMA.Helpers.e396tw_two_digit n p hp hr hn
