import OMAStatements.S_mo_255229
import Mathlib

namespace OMA.Helpers.BetaGuess

open intervalIntegral

theorem cont_prod (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Continuous fun u : ℝ => u ^ a * (1 - u) ^ b :=
  (Real.continuous_rpow_const ha).mul
    ((Real.continuous_rpow_const hb).comp (continuous_const.sub continuous_id))

/-- On `[0, 1]`, `u^k (1-u)^k ≤ u^a (1-u)^b` when `0 ≤ a, b ≤ k`. -/
theorem pt_lower (k : ℕ) (a b u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hak : a ≤ k) (hbk : b ≤ k)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ k * (1 - u) ^ k ≤ u ^ a * (1 - u) ^ b := by
  have h1 : u ^ k ≤ u ^ a := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' hu0 hu1 ha hak
  have h2 : (1 - u) ^ k ≤ (1 - u) ^ b := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) hb hbk
  exact mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (Real.rpow_nonneg hu0 _)

theorem int_lower (k : ℕ) (x a b : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hak : a ≤ k) (hbk : b ≤ k) :
    ∫ u in (0:ℝ)..x, u ^ k * (1 - u) ^ k ≤ ∫ u in (0:ℝ)..x, u ^ a * (1 - u) ^ b := by
  apply integral_mono_on hx0
  · exact ((continuous_pow k).mul ((continuous_pow k).comp
      (continuous_const.sub continuous_id))).intervalIntegrable _ _
  · exact (cont_prod a b ha hb).intervalIntegrable _ _
  · intro u hu
    exact pt_lower k a b u ha hb hak hbk hu.1 (hu.2.trans hx1)

theorem poly2 : ∫ u in (0:ℝ)..1, u ^ 2 * (1 - u) ^ 2 = 1 / 30 := by
  have : (fun u : ℝ => u ^ 2 * (1 - u) ^ 2) = fun u => u ^ 2 - 2 * u ^ 3 + u ^ 4 := by
    funext u; ring
  rw [this, integral_add, integral_sub, integral_const_mul]
  · simp [integral_pow]; norm_num
  all_goals first
    | exact (continuous_pow _).intervalIntegrable _ _
    | exact ((continuous_const.mul (continuous_pow _))).intervalIntegrable _ _
    | exact ((continuous_pow _).sub (continuous_const.mul (continuous_pow _))).intervalIntegrable _ _

theorem poly1 (x : ℝ) : ∫ u in (0:ℝ)..x, u ^ 1 * (1 - u) ^ 1 = x ^ 2 / 2 - x ^ 3 / 3 := by
  have : (fun u : ℝ => u ^ 1 * (1 - u) ^ 1) = fun u => u ^ 1 - u ^ 2 := by
    funext u; ring
  rw [this, integral_sub]
  · simp [integral_pow]; ring
  all_goals exact (continuous_pow _).intervalIntegrable _ _

/-- The left side is at most `30 (1 - t)` in absolute value (with `p = 1/2`, `φ = 2`). -/
theorem lhs_small (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |OMA.S_mo_255229.lhs t (1 / 2) 2| ≤ 30 * (1 - t) := by
  unfold OMA.S_mo_255229.lhs
  have key : ∀ s ∈ Set.uIoc t 1,
      ‖(1 / 2 : ℝ) ^ (s * 2) * (1 - 1 / 2) ^ (2 * (1 - s)) /
        OMA.S_mo_255229.betaFn (1 + s * 2) (1 + 2 * (1 - s))‖ ≤ 30 := by
    intro s hs
    rw [Set.uIoc_of_le ht1] at hs
    have hs0 : 0 ≤ s := by linarith [hs.1]
    have hs1 : s ≤ 1 := hs.2
    have hB : 1 / 30 ≤ OMA.S_mo_255229.betaFn (1 + s * 2) (1 + 2 * (1 - s)) := by
      unfold OMA.S_mo_255229.betaFn
      rw [← poly2]
      have e1 : 1 + s * 2 - 1 = s * 2 := by ring
      have e2 : 1 + 2 * (1 - s) - 1 = 2 * (1 - s) := by ring
      rw [e1, e2]
      exact int_lower 2 1 (s * 2) (2 * (1 - s)) zero_le_one le_rfl (by positivity)
        (by nlinarith) (by push_cast; nlinarith) (by push_cast; nlinarith)
    have hnum0 : 0 ≤ (1 / 2 : ℝ) ^ (s * 2) * (1 - 1 / 2) ^ (2 * (1 - s)) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
    have hnum1 : (1 / 2 : ℝ) ^ (s * 2) * (1 - 1 / 2) ^ (2 * (1 - s)) ≤ 1 := by
      have a1 : (1 / 2 : ℝ) ^ (s * 2) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
      have a2 : (1 - 1 / 2 : ℝ) ^ (2 * (1 - s)) ≤ 1 :=
        Real.rpow_le_one (by norm_num) (by norm_num) (by nlinarith)
      have a2' : 0 ≤ (1 - 1 / 2 : ℝ) ^ (2 * (1 - s)) := Real.rpow_nonneg (by norm_num) _
      nlinarith
    have hBpos : 0 < OMA.S_mo_255229.betaFn (1 + s * 2) (1 + 2 * (1 - s)) := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum0 hBpos.le), div_le_iff₀ hBpos]
    nlinarith
  have := norm_integral_le_of_norm_le_const key
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - t)] at this
  exact this

/-- Exponents at `t = 999/1000`, `φ = 2`. -/
theorem incBeta_big :
    1 / 12 ≤ OMA.S_mo_255229.incBeta (1 / 2) ((999 / 1000 : ℝ) * 2)
      (1 + 2 * (1 - 999 / 1000)) := by
  unfold OMA.S_mo_255229.incBeta
  have h := int_lower 1 (1 / 2) ((999 / 1000 : ℝ) * 2 - 1) (1 + 2 * (1 - 999 / 1000) - 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [poly1] at h
  norm_num at h ⊢
  linarith

theorem betaFn_pos_le :
    0 < OMA.S_mo_255229.betaFn ((999 / 1000 : ℝ) * 2) (1 + 2 * (1 - 999 / 1000)) ∧
    OMA.S_mo_255229.betaFn ((999 / 1000 : ℝ) * 2) (1 + 2 * (1 - 999 / 1000)) ≤ 1 := by
  unfold OMA.S_mo_255229.betaFn
  constructor
  · have h := int_lower 1 1 ((999 / 1000 : ℝ) * 2 - 1) (1 + 2 * (1 - 999 / 1000) - 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [poly1] at h
    norm_num at h ⊢
    linarith
  · have key : ∀ u ∈ Set.uIoc (0:ℝ) 1,
        ‖u ^ ((999 / 1000 : ℝ) * 2 - 1) * (1 - u) ^ ((1 : ℝ) + 2 * (1 - 999 / 1000) - 1)‖ ≤ 1 := by
      intro u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu0 : 0 ≤ u := hu.1.le
      have hu1 : u ≤ 1 := hu.2
      have a1 : u ^ ((999 / 1000 : ℝ) * 2 - 1) ≤ 1 := Real.rpow_le_one hu0 hu1 (by norm_num)
      have a2 : (1 - u) ^ ((1 : ℝ) + 2 * (1 - 999 / 1000) - 1) ≤ 1 :=
        Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
      have b1 : 0 ≤ u ^ ((999 / 1000 : ℝ) * 2 - 1) := Real.rpow_nonneg hu0 _
      have b2 : 0 ≤ (1 - u) ^ ((1 : ℝ) + 2 * (1 - 999 / 1000) - 1) :=
        Real.rpow_nonneg (by linarith) _
      have hm : 0 ≤ u ^ ((999 / 1000 : ℝ) * 2 - 1) * (1 - u) ^ ((1 : ℝ) + 2 * (1 - 999 / 1000) - 1) :=
        mul_nonneg b1 b2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
    have := norm_integral_le_of_norm_le_const key
    have h2 := le_abs_self (∫ u in (0:ℝ)..1,
      u ^ ((999 / 1000 : ℝ) * 2 - 1) * (1 - u) ^ ((1 : ℝ) + 2 * (1 - 999 / 1000) - 1))
    rw [Real.norm_eq_abs] at this
    norm_num at this h2 ⊢
    linarith

end OMA.Helpers.BetaGuess

open OMA.Helpers.BetaGuess in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255229.main) := by
  have hl := lhs_small (999 / 1000) (by norm_num) (by norm_num)
  have hl' := (abs_le.mp hl).2
  have hI := incBeta_big
  obtain ⟨hB0, hB1⟩ := betaFn_pos_le
  rintro (h | h)
  · have e := h (999 / 1000) (1 / 2) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    rw [e] at hl'
    linarith
  · have e := h (999 / 1000) (1 / 2) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    rw [e] at hl'
    have hq : OMA.S_mo_255229.incBeta (1 / 2) ((999 / 1000 : ℝ) * 2) (1 + 2 * (1 - 999 / 1000)) ≤
        OMA.S_mo_255229.incBeta (1 / 2) ((999 / 1000 : ℝ) * 2) (1 + 2 * (1 - 999 / 1000)) /
          OMA.S_mo_255229.betaFn ((999 / 1000 : ℝ) * 2) (1 + 2 * (1 - 999 / 1000)) := by
      rw [le_div_iff₀ hB0]
      have : 0 ≤ OMA.S_mo_255229.incBeta (1 / 2) ((999 / 1000 : ℝ) * 2)
          (1 + 2 * (1 - 999 / 1000)) := by linarith
      nlinarith
    linarith
