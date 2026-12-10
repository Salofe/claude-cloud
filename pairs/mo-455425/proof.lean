import OMAStatements.S_mo_455425
import Mathlib

/-! `x ↦ x + 1` has inverse `x ↦ x - 1`. The polynomial `x^101 + x^3 + 17` is strictly increasing (odd powers
are), continuous, at least `x` for `x ≥ 1` and at most `x + 17` for `x ≤ -1`, so it tends to `±∞` and is onto by
the intermediate value theorem. -/

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_455425.main := by
  refine ⟨⟨fun a b h => by simpa using h, fun y => ⟨y - 1, by ring⟩⟩, ?_⟩
  have hmono : StrictMono (fun x : ℝ => x ^ 101 + x ^ 3 + 17) := by
    intro a b hab
    have h1 := (Odd.strictMono_pow (R := ℝ) (show Odd 101 by decide)) hab
    have h2 := (Odd.strictMono_pow (R := ℝ) (show Odd 3 by decide)) hab
    simp only at h1 h2 ⊢
    linarith
  refine ⟨hmono.injective, ?_⟩
  have hc : Continuous (fun x : ℝ => x ^ 101 + x ^ 3 + 17) := by fun_prop
  refine hc.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have h1 : x ≤ x ^ 101 := by
      calc x = x ^ 1 := (pow_one x).symm
        _ ≤ x ^ 101 := pow_le_pow_right₀ hx (by norm_num)
    have h2 : 0 ≤ x ^ 3 := by positivity
    simp only [id]
    linarith
  · have ht : Tendsto (fun x : ℝ => x + 17) atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id
    refine tendsto_atBot_mono' atBot ?_ ht
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
    have hy : 1 ≤ -x := by linarith
    have h1 : -x ≤ (-x) ^ 101 := by
      calc -x = (-x) ^ 1 := (pow_one _).symm
        _ ≤ (-x) ^ 101 := pow_le_pow_right₀ hy (by norm_num)
    have h2 : 0 ≤ (-x) ^ 3 := by positivity
    have e1 : (-x) ^ 101 = -(x ^ 101) := by rw [neg_pow]; norm_num
    have e2 : (-x) ^ 3 = -(x ^ 3) := by rw [neg_pow]; norm_num
    linarith
