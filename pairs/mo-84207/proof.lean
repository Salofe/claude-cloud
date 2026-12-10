import OMAStatements.S_mo_84207
import Mathlib

/-! The classical pigeonhole argument. Write each `a ∈ S` as `2^i * m` with `m` odd (`m = ordCompl[2] a`).
The odd numbers in `[1, n]` are the `(n + 1) / 2` numbers `2t + 1` with `t < (n + 1) / 2`, so two distinct
elements `a = 2^i m`, `b = 2^j m` share the odd part; the one with the smaller power of two divides the other. -/

namespace OMA.Helpers

theorem oddpart84207 {a : ℕ} (ha : a ≠ 0) : Odd (ordCompl[2] a) := by
  have h := Nat.coprime_ordCompl Nat.prime_two ha
  rcases Nat.even_or_odd (ordCompl[2] a) with he | ho
  · exfalso
    have h2 : 2 ∣ ordCompl[2] a := he.two_dvd
    have := Nat.Coprime.eq_one_of_dvd h h2
    omega
  · exact ho

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_84207.main := by
  intro n S hS hcard
  set T : Finset ℕ := (Finset.range ((n + 1) / 2)).image (fun t => 2 * t + 1) with hT
  have hTcard : T.card = (n + 1) / 2 := by
    rw [hT, Finset.card_image_of_injective _ (fun x y h => by omega)]
    simp
  have hmaps : ∀ a ∈ S, ordCompl[2] a ∈ T := by
    intro a ha
    have ha' := hS ha
    rw [Finset.mem_Icc] at ha'
    have hne : a ≠ 0 := by omega
    obtain ⟨t, ht⟩ := oddpart84207 hne
    have hle : ordCompl[2] a ≤ a := Nat.div_le_self _ _
    rw [hT, Finset.mem_image]
    refine ⟨t, ?_, ht.symm⟩
    rw [Finset.mem_range]
    omega
  obtain ⟨a, ha, b, hb, hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by rw [hTcard]; exact hcard) hmaps
  have ea := Nat.ordProj_mul_ordCompl_eq_self a 2
  have eb := Nat.ordProj_mul_ordCompl_eq_self b 2
  rcases le_total (a.factorization 2) (b.factorization 2) with h | h
  · refine ⟨a, ha, b, hb, hab, ?_⟩
    rw [← ea, ← eb, heq]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 h) _
  · refine ⟨b, hb, a, ha, fun e => hab e.symm, ?_⟩
    rw [← ea, ← eb, heq]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 h) _
