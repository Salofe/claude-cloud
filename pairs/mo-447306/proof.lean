import OMAStatements.S_mo_447306
import Mathlib

namespace OMA.Helpers
open OMA.S_mo_447306

def m447red {n : ℕ} (x : Fin n → ℤ) : Fin n → Bool := fun i => decide (x i % 2 = 1)

lemma m447_pt (a b : ℤ) :
    ((a - b) % 2) ^ 2 = if decide (a % 2 = 1) ≠ decide (b % 2 = 1) then 1 else 0 := by
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · have h : (a - b) % 2 = 0 := by omega
    rw [h]; simp [ha, hb]
  · have h : (a - b) % 2 = 1 := by omega
    rw [h]; simp [ha, hb]
  · have h : (a - b) % 2 = 1 := by omega
    rw [h]; simp [ha, hb]
  · have h : (a - b) % 2 = 0 := by omega
    rw [h]; simp [ha, hb]

lemma m447_dist {n : ℕ} (x y : Fin n → ℤ) :
    ∑ i, ((x i - y i) % 2) ^ 2 = (hammingDist (m447red x) (m447red y) : ℤ) := by
  rw [hammingDist, Finset.natCast_card_filter]
  exact Finset.sum_congr rfl fun i _ => m447_pt (x i) (y i)

lemma m447_short {n : ℕ} (v : Fin n → ℤ) (hpos : ∃ i, v i % 2 = 1)
    (hlt : ∑ i, (v i % 2) ^ 2 < 4) : hasShortRepresentative v := by
  have hev : ∀ i, 2 ∣ v i - v i % 2 := fun i => ⟨v i / 2, by omega⟩
  by_cases h4 : 4 ∣ ∑ i, (v i - v i % 2)
  · exact ⟨fun i => v i % 2, ⟨hev, h4⟩, hlt⟩
  · obtain ⟨i0, hi0⟩ := hpos
    have h2 : 2 ∣ ∑ i, (v i - v i % 2) := Finset.dvd_sum fun i _ => hev i
    have hrw : ∀ i, v i - (v i % 2 - 2 * (if i = i0 then (1 : ℤ) else 0))
        = (v i - v i % 2) + 2 * (if i = i0 then (1 : ℤ) else 0) := fun i => by ring
    refine ⟨fun i => v i % 2 - 2 * (if i = i0 then 1 else 0), ⟨?_, ?_⟩, ?_⟩
    · intro i
      show 2 ∣ v i - (v i % 2 - 2 * (if i = i0 then (1 : ℤ) else 0))
      rw [hrw i]
      exact dvd_add (hev i) (dvd_mul_right 2 _)
    · show 4 ∣ ∑ i, (v i - (v i % 2 - 2 * (if i = i0 then (1 : ℤ) else 0)))
      simp only [hrw]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      generalize ∑ i, (v i - v i % 2) = S at h2 h4 ⊢
      omega
    · show ∑ i, (v i % 2 - 2 * (if i = i0 then (1 : ℤ) else 0)) ^ 2 < 4
      have : ∀ i, (v i % 2 - 2 * (if i = i0 then (1 : ℤ) else 0)) ^ 2 = (v i % 2) ^ 2 := by
        intro i
        split_ifs with h
        · subst h; rw [hi0]; norm_num
        · simp
      simp only [this]
      exact hlt

lemma m447_code {n : ℕ} {C : Finset (IntVector (Fin n))} (hsep : IsSeparated C) :
    IsBinaryCode (C.image m447red) := by
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  have hxy : x ≠ y := fun h => hab (h ▸ rfl)
  by_contra hlt
  push Not at hlt
  apply hsep x hx y hy hxy
  apply m447_short
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    refine ⟨i, ?_⟩
    simp only [m447red, Pi.sub_apply] at hi ⊢
    rcases Int.emod_two_eq_zero_or_one (x i) with h1 | h1 <;>
      rcases Int.emod_two_eq_zero_or_one (y i) with h2 | h2 <;> simp [h1, h2] at hi <;> omega
  · have := m447_dist x y
    simp only [Pi.sub_apply]
    rw [this]
    exact_mod_cast hlt

lemma m447_pair {n : ℕ} {C : Finset (IntVector (Fin n))} (hsep : IsSeparated C)
    {p q : IntVector (Fin n)} (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q)
    (h : m447red p = m447red q) :
    2 ∣ (∑ i, p i) - ∑ i, q i ∧ ¬ 4 ∣ (∑ i, p i) - ∑ i, q i := by
  have hev : ∀ i, 2 ∣ p i - q i := by
    intro i
    have := congrFun h i
    simp only [m447red] at this
    rcases Int.emod_two_eq_zero_or_one (p i) with h1 | h1 <;>
      rcases Int.emod_two_eq_zero_or_one (q i) with h2 | h2 <;> simp [h1, h2] at this <;> omega
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => hev i
  · intro h4
    apply hsep p hp q hq hpq
    refine ⟨0, ⟨?_, ?_⟩, by simp⟩
    · intro i; simpa using hev i
    · simpa [Finset.sum_sub_distrib] using h4

lemma m447_fib {n : ℕ} {C : Finset (IntVector (Fin n))} (hsep : IsSeparated C) :
    ∀ b ∈ C.image m447red, (C.filter fun a => m447red a = b).card ≤ 2 := by
  intro b _
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, y, hy, u, hu, hxy, hxu, hyu⟩ := Finset.two_lt_card.mp hc
  simp only [Finset.mem_filter] at hx hy hu
  have e1 := m447_pair hsep hx.1 hy.1 hxy (hx.2.trans hy.2.symm)
  have e2 := m447_pair hsep hy.1 hu.1 hyu (hy.2.trans hu.2.symm)
  have e3 := m447_pair hsep hx.1 hu.1 hxu (hx.2.trans hu.2.symm)
  generalize ∑ i, x i = Sx at e1 e3
  generalize ∑ i, y i = Sy at e1 e2
  generalize ∑ i, u i = Su at e2 e3
  omega

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447306.main) := by
  rintro ⟨n, -, C, hsep, h⟩
  have h1 := h (C.image OMA.Helpers.m447red) (OMA.Helpers.m447_code hsep)
  have h2 := Finset.card_le_mul_card_image C 2 (OMA.Helpers.m447_fib hsep)
  omega

