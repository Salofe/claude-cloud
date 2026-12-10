import OMAStatements.S_mo_270682
import Mathlib

/-! Integers have norm at most one in an ultrametric field and `a` is bounded, say by `M`, so the
ultrametric inequality bounds every sum by `M ‖b‖^(2n)`. Thus `‖b‖^n ≤ M ‖b‖^(2n)`, i.e.
`1 ≤ M ‖b‖^n` for all `n`, which fails for large `n` because `‖b‖ < 1`. -/

open Filter Topology OMA.S_mo_270682

theorem OMA.solution : type_of% @OMA.S_mo_270682.main := by
  intro K _ _ _ _ b hb0 hb1
  rintro ⟨a, ha, hs⟩
  obtain ⟨M, hM⟩ := (ha.norm.bddAbove_range_of_cofinite : BddAbove (Set.range fun i => ‖a i‖))
  have hM' : ∀ i, ‖a i‖ ≤ M := fun i => hM ⟨i, rfl⟩
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM' 0)
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have key : ∀ n : ℕ, ‖b‖ ^ n ≤ M * ‖b‖ ^ (2 * n) := by
    intro n
    rw [← norm_pow, ← (hs n).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) (fun i => ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, ← pow_mul]
    have hc : ‖((coeffZ i n : ℤ) : K)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one K _
    have h1 : ‖a i‖ * ‖((coeffZ i n : ℤ) : K)‖ ≤ M := by
      calc ‖a i‖ * ‖((coeffZ i n : ℤ) : K)‖ ≤ M * 1 :=
            mul_le_mul (hM' i) hc (norm_nonneg _) hM0
        _ = M := mul_one M
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (M + 1) by positivity) hb1
  have h1 := key n
  have h2 : ‖b‖ ^ (2 * n) = ‖b‖ ^ n * ‖b‖ ^ n := by rw [two_mul, pow_add]
  rw [h2] at h1
  have hpn : 0 < ‖b‖ ^ n := by positivity
  have h3 : 1 ≤ M * ‖b‖ ^ n := by
    have : ‖b‖ ^ n * 1 ≤ ‖b‖ ^ n * (M * ‖b‖ ^ n) := by nlinarith
    exact le_of_mul_le_mul_left this hpn
  rw [lt_div_iff₀ (by positivity)] at hn
  nlinarith
