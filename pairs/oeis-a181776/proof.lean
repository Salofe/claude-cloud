import OMAStatements.S_oeis_a181776
import Mathlib

/-! Disproof of the displayed formula with the positive sign. Carmichael's function satisfies
`λ(n) ≤ φ(n) ≤ n`, so `λ(λ(n)) ≤ n`. For large `n` (`ε n > -1/2`, `log log log n > 0`) the right
side is `n · exp(positive) > n`, so the set `s` would be finite and could not have density one. -/

namespace OMA.Helpers

open Filter OMA.S_oeis_a181776

theorem carm181776_le (n : ℕ) : carmichael n ≤ n := by
  unfold carmichael
  split_ifs with h
  · exact Nat.zero_le n
  · have : NeZero n := ⟨h⟩
    have hd := Group.exponent_dvd_card (G := (ZMod n)ˣ)
    rw [ZMod.card_units_eq_totient] at hd
    exact le_trans (Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero h)) hd) (Nat.totient_le n)

theorem log181776_pos (n : ℕ) (hn : 65536 ≤ n) :
    1 < Real.log (Real.log n) ∧ 0 < Real.log (Real.log (Real.log n)) := by
  have h2 := Real.log_two_gt_d9
  have he := Real.exp_one_lt_d9
  have hn' : (65536 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : (3 : ℝ) < Real.log n := by
    have : Real.log (65536 : ℝ) = 16 * Real.log 2 := by
      rw [show (65536 : ℝ) = 2 ^ 16 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) hn'
    linarith
  have hll : 1 < Real.log (Real.log n) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith
  exact ⟨hll, Real.log_pos hll⟩

end OMA.Helpers

open Filter OMA.Helpers OMA.S_oeis_a181776 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181776.main) := by
  rintro ⟨s, ε, hdens, hε, hs⟩
  have hev : ∀ᶠ n in atTop, -(1/2 : ℝ) < ε n :=
    hε.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hev
  set N0 := max N1 65536
  have hsub : ∀ n ∈ s, n < N0 := by
    intro n hn
    by_contra hge
    push_neg at hge
    have h1 : -(1/2 : ℝ) < ε n := hN1 n (le_trans (le_max_left _ _) hge)
    obtain ⟨h2, h3⟩ := log181776_pos n (le_trans (le_max_right _ _) hge)
    have hnpos : (0 : ℝ) < n := by
      have : (65536 : ℕ) ≤ n := le_trans (le_max_right _ _) hge
      exact_mod_cast (show 0 < n by omega)
    have hX : 0 < (1 + ε n) * (Real.log (Real.log n)) ^ 2 * Real.log (Real.log (Real.log n)) :=
      mul_pos (mul_pos (by linarith) (by positivity)) h3
    have hgt : (n : ℝ) < (n : ℝ) *
        Real.exp ((1 + ε n) * (Real.log (Real.log n)) ^ 2 * Real.log (Real.log (Real.log n))) := by
      have := Real.one_lt_exp_iff.mpr hX
      nlinarith
    rw [← hs n hn] at hgt
    have hle : carmichael (carmichael n) ≤ n :=
      le_trans (carm181776_le _) (carm181776_le n)
    have : (carmichael (carmichael n) : ℝ) ≤ n := by exact_mod_cast hle
    linarith
  have hcount : ∀ N, (countBelow s N : ℝ) ≤ N0 := by
    intro N
    have : countBelow s N ≤ N0 := by
      classical
      unfold countBelow
      calc ((Finset.range N).filter (· ∈ s)).card ≤ (Finset.range N0).card := by
            apply Finset.card_le_card
            intro n hn
            rw [Finset.mem_filter] at hn
            exact Finset.mem_range.mpr (hsub n hn.2)
        _ = N0 := Finset.card_range N0
    exact_mod_cast this
  have hlim : Tendsto (fun N : ℕ => (N0 : ℝ) / N) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (N0 : ℝ)
  have hle : (1 : ℝ) ≤ 0 := by
    refine le_of_tendsto_of_tendsto hdens hlim (Eventually.of_forall fun N => ?_)
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp
    · exact div_le_div_of_nonneg_right (hcount N) (by positivity)
  norm_num at hle
