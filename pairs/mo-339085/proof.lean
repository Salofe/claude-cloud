import OMAStatements.S_mo_339085
import Mathlib

/-!
Proof of the statement for MathOverflow 339085 (largest common modulus of `x ^ 2 - r t` and
`2 x + M`).

Odd `M`: any admissible `T` divides `(2x + M)(M - 2x) + 4 (x ^ 2 - r t) = M ^ 2 - 4 r t`, which is
odd and nonzero; the value `T₀ = |M ^ 2 - 4 r t|` is attained with `2 x = T₀ - M`, since then
`4 (x ^ 2 - r t) = T₀ (T₀ - 2 M ± 1)` and `T₀` is odd.
Even `M = 2 m`, `e = m ^ 2 - r t`, `a = |e|`: any admissible `T` divides
`2 (x ^ 2 - r t) - (2 x + 2 m)(x - m) = 2 e`, so `T ≤ 2 a`; if `a` is even, `T = 2 a` would force
`a ∣ x + m` and then `2 a ∣ a (k (a k - 2 m) ± 1)`, i.e. an odd number is even. The value `a`
is attained at `x = -m`, and for odd `a` the value `2 a` at `x = a - m`.
`e ≠ 0`: otherwise `r ∣ m ^ 2` with `r` coprime to `m`, so `r` is a unit, but the size condition
gives `r ≥ c K ^ (1/4 + ε) ≥ 2` once `K ≥ max 1 ((2 / c) ^ 4)`.
-/

namespace OMA.Helpers

/-- Odd `M`: the greatest admissible modulus is `|M ^ 2 - 4 r t|`. -/
theorem odd_case339085 (r t M : ℤ) (hM : ¬ 2 ∣ M) :
    IsGreatest {T : ℤ | 0 < T ∧ ∃ x : ℤ, T ∣ (x ^ 2 - r * t) ∧ T ∣ (2 * x + M)}
      |M ^ 2 - 4 * r * t| := by
  have hodd : ¬ 2 ∣ M ^ 2 - 4 * r * t := by
    intro h
    apply hM
    have h2 : (2 : ℤ) ∣ M ^ 2 := by
      have : M ^ 2 = (M ^ 2 - 4 * r * t) + 2 * (2 * r * t) := by ring
      rw [this]; exact dvd_add h (dvd_mul_right _ _)
    exact Int.prime_two.dvd_of_dvd_pow h2
  have hne : M ^ 2 - 4 * r * t ≠ 0 := fun h => hodd (h ▸ dvd_zero _)
  constructor
  · refine ⟨abs_pos.2 hne, ?_⟩
    set T0 := |M ^ 2 - 4 * r * t| with hT0
    have hT0odd : ¬ 2 ∣ T0 := by rw [hT0, dvd_abs]; exact hodd
    have hev : 2 ∣ T0 - M := by omega
    obtain ⟨x, hx⟩ := hev
    refine ⟨x, ?_, ?_⟩
    · have hcop : IsCoprime T0 4 := by
        rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
        apply IsCoprime.pow_right
        obtain ⟨k, hk⟩ : ∃ k, T0 = 2 * k + 1 := ⟨T0 / 2, by omega⟩
        exact ⟨1, -k, by rw [hk]; ring⟩
      apply hcop.dvd_of_dvd_mul_left
      have hsq : M ^ 2 - 4 * r * t = T0 ∨ M ^ 2 - 4 * r * t = -T0 := by
        rcases abs_choice (M ^ 2 - 4 * r * t) with h | h <;> [left; right] <;> rw [hT0, h] <;> ring
      rcases hsq with h | h
      · exact ⟨T0 - 2 * M + 1, by linear_combination h - (T0 - M + 2 * x) * hx⟩
      · exact ⟨T0 - 2 * M - 1, by linear_combination h - (T0 - M + 2 * x) * hx⟩
    · exact ⟨1, by omega⟩
  · rintro T ⟨hT, x, h1, h2⟩
    have hd : T ∣ M ^ 2 - 4 * r * t := by
      have : M ^ 2 - 4 * r * t = (2 * x + M) * (M - 2 * x) + 4 * (x ^ 2 - r * t) := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_right h1 _)
    have := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hd)
    exact this


/-- Even `M = 2 m`: with `e = m ^ 2 - r t ≠ 0` and `a = |e|`, the greatest admissible modulus is
`a` when `a` is even and `2 a` when `a` is odd. -/
theorem even_case339085 (r t m : ℤ) (he : m ^ 2 - r * t ≠ 0) :
    IsGreatest {T : ℤ | 0 < T ∧ ∃ x : ℤ, T ∣ (x ^ 2 - r * t) ∧ T ∣ (2 * x + 2 * m)}
      (if 2 ∣ |m ^ 2 - r * t| then |m ^ 2 - r * t| else 2 * |m ^ 2 - r * t|) := by
  set e := m ^ 2 - r * t with he_def
  set a := |e| with ha_def
  have ha0 : 0 < a := abs_pos.2 he
  have hea : e = a ∨ e = -a := by
    rcases abs_choice e with h | h
    · left; rw [ha_def, h]
    · right; rw [ha_def, h]; ring
  -- every admissible modulus divides `2 e`
  have hdiv : ∀ T x : ℤ, T ∣ x ^ 2 - r * t → T ∣ 2 * x + 2 * m → T ∣ 2 * e := by
    intro T x h1 h2
    have : 2 * e = 2 * (x ^ 2 - r * t) - (2 * x + 2 * m) * (x - m) := by rw [he_def]; ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_left h2 _)
  have hdiv2a : ∀ T x : ℤ, T ∣ x ^ 2 - r * t → T ∣ 2 * x + 2 * m → T ∣ 2 * a := by
    intro T x h1 h2
    rcases hea with h | h
    · rw [← h]; exact hdiv T x h1 h2
    · have := hdiv T x h1 h2
      rw [h] at this
      have h' : 2 * a = -(2 * -a) := by ring
      rw [h']; exact dvd_neg.2 this
  constructor
  · split_ifs with h2a
    · refine ⟨ha0, -m, ?_, ⟨0, by ring⟩⟩
      have : (-m) ^ 2 - r * t = e := by rw [he_def]; ring
      rw [this]; exact abs_dvd_self e
    · refine ⟨by linarith, a - m, ?_, ⟨1, by ring⟩⟩
      obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
      rcases hea with h | h
      · refine ⟨k + 1 - m, ?_⟩
        have : (a - m) ^ 2 - r * t = a ^ 2 - 2 * a * m + e := by rw [he_def]; ring
        rw [this, h]
        linear_combination a * hk
      · refine ⟨k - m, ?_⟩
        have : (a - m) ^ 2 - r * t = a ^ 2 - 2 * a * m + e := by rw [he_def]; ring
        rw [this, h]
        linear_combination a * hk
  · rintro T ⟨hT, x, h1, h2⟩
    have hT2a : T ≤ 2 * a := Int.le_of_dvd (by linarith) (hdiv2a T x h1 h2)
    split_ifs with h2a
    · by_contra hlt
      push Not at hlt
      -- `T` divides `2 a` and exceeds `a`, so `T = 2 a`
      obtain ⟨q, hq⟩ := hdiv2a T x h1 h2
      have hq1 : q = 1 := by
        have hqpos : 0 < q := by nlinarith
        by_contra hq1
        have : 2 ≤ q := by omega
        nlinarith
      subst hq1
      have hTa : T = 2 * a := by linarith
      subst hTa
      obtain ⟨b, hb⟩ := h2a
      -- `2 a ∣ 2 (x + m)`, so `a ∣ x + m`
      obtain ⟨k, hk⟩ : a ∣ x + m := by
        obtain ⟨j, hj⟩ := h2
        exact ⟨j, by linarith⟩
      have hx : x = a * k - m := by linarith
      obtain ⟨j, hj⟩ := h1
      rw [hx] at hj
      have hexp : (a * k - m) ^ 2 - r * t = a * (k * (a * k - 2 * m)) + e := by rw [he_def]; ring
      rw [hexp] at hj
      rcases hea with h | h
      · rw [h] at hj
        have hj' : k * (a * k - 2 * m) + 1 = 2 * j := by
          have := mul_left_cancel₀ ha0.ne' (show a * (k * (a * k - 2 * m) + 1) = a * (2 * j) by linarith)
          exact this
        rw [hb] at hj'
        have : k * (2 * b * k - 2 * m) = 2 * (k * (b * k - m)) := by ring
        rw [this] at hj'
        omega
      · rw [h] at hj
        have hj' : k * (a * k - 2 * m) - 1 = 2 * j := by
          have := mul_left_cancel₀ ha0.ne' (show a * (k * (a * k - 2 * m) - 1) = a * (2 * j) by linarith)
          exact this
        rw [hb] at hj'
        have : k * (2 * b * k - 2 * m) = 2 * (k * (b * k - m)) := by ring
        rw [this] at hj'
        omega
    · exact hT2a

/-- If `r ≥ 2` is coprime to `2 m`, then `m ^ 2 ≠ r t`. -/
theorem ne_zero339085 (r t m : ℤ) (hr : 2 ≤ r) (hc : IsCoprime r (2 * m)) : m ^ 2 - r * t ≠ 0 := by
  intro h
  have hcm : IsCoprime r m := hc.of_mul_right_right
  have hdvd : r ∣ m ^ 2 := ⟨t, by linarith⟩
  have hu : IsUnit r := (hcm.pow_right (n := 2)).isUnit_of_dvd' (dvd_refl r) hdvd
  rcases Int.isUnit_iff.1 hu with h1 | h1 <;> omega

/-- For `K ≥ max 1 ((2 / c) ^ 4)`, `c * K ^ (1 / 4 + ε) ≥ 2`. -/
theorem big339085 (ε c K : ℝ) (hε : 0 < ε) (hc : 0 < c) (hK : max 1 ((2 / c) ^ 4) ≤ K) :
    2 ≤ c * K ^ ((1 : ℝ) / 4 + ε) := by
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
  have hK2 : (2 / c) ^ 4 ≤ K := le_trans (le_max_right _ _) hK
  have hK0 : 0 ≤ K := by linarith
  have h1 : K ^ ((1 : ℝ) / 4) ≤ K ^ ((1 : ℝ) / 4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
  have h4 : (K ^ ((1 : ℝ) / 4)) ^ 4 = K := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK0]
    norm_num
  have h2 : 2 / c ≤ K ^ ((1 : ℝ) / 4) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (Real.rpow_nonneg hK0 _)
    rw [h4]; exact hK2
  have h3 : 2 = c * (2 / c) := by field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left (h2.trans h1) hc.le

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_339085.main := by
  intro ε c C hε hc hcC
  refine ⟨max 1 ((2 / c) ^ 4), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro K hK
  dsimp only
  intro r t M hrt hrM htM hr ht hM
  have hr2 : 2 ≤ r := by
    have h := le_trans (OMA.Helpers.big339085 ε c K hε hc hK) hr.1
    exact_mod_cast h
  by_cases h2 : (2 : ℤ) ∣ M
  · obtain ⟨m, rfl⟩ := h2
    rw [if_pos ⟨m, rfl⟩, show 2 * m / 2 = m by omega]
    exact OMA.Helpers.even_case339085 r t m (OMA.Helpers.ne_zero339085 r t m hr2 hrM)
  · rw [if_neg h2]
    exact OMA.Helpers.odd_case339085 r t M h2
