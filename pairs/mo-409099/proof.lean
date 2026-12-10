import OMAStatements.S_mo_409099
import Mathlib

namespace OMA.Helpers.LaneEmden409099

open OMA.S_mo_409099 Filter Topology

theorem dd_scale (f : ℝ → ℝ) (c : ℝ) :
    deriv (deriv (fun t => f (c * t))) 0 = c ^ 2 * deriv (deriv f) 0 := by
  have h1 : deriv (fun t => f (c * t)) = fun t => c * deriv f (c * t) := by
    funext t; rw [show (fun t => f (c * t)) = (f <| c * ·) from rfl, deriv_comp_mul_left, smul_eq_mul]
  rw [h1, deriv_const_mul_field']
  have h2 : deriv (fun t => deriv f (c * t)) 0 = c * deriv (deriv f) (c * 0) := by
    rw [show (fun t => deriv f (c * t)) = (deriv f <| c * ·) from rfl, deriv_comp_mul_left, smul_eq_mul]
  show c * deriv (fun t => deriv f (c * t)) 0 = _
  rw [h2, mul_zero]; ring

theorem dd_div (f : ℝ → ℝ) (A : ℝ) :
    deriv (deriv (fun t => f t / A)) 0 = deriv (deriv f) 0 / A := by
  have h1 : deriv (fun t => f t / A) = fun t => deriv f t / A := by
    funext t; exact deriv_div_const A
  rw [h1]; exact deriv_div_const A

theorem lap_scaled {N : ℕ} (f : Space N → ℝ) (z : Space N) (r A : ℝ) (x : Space N) :
    lap (scaled f z r A) x = r ^ 2 / A * lap f (zoom z r x) := by
  unfold lap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e : (fun t : ℝ => scaled f z r A (x + t • Pi.single i 1)) =
      fun t => (fun s : ℝ => f (zoom z r x + s • Pi.single i 1)) (r * t) / A := by
    funext t; simp only [scaled, zoom, smul_add, smul_smul]; congr 2; abel
  rw [e, dd_div]
  have h := dd_scale (fun s : ℝ => f (zoom z r x + s • Pi.single i 1)) r
  rw [h]; ring


theorem coeff_pow (M α β γ p q : ℝ) (hM : 0 < M) :
    coeff M⁻¹ (M ^ α) (M ^ β) (M ^ γ) p q = M ^ (-2 + α * p + β * q - γ) := by
  unfold coeff
  have h2 : M⁻¹ ^ 2 = M ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hM.le, Real.rpow_two, inv_pow]
  rw [h2, ← Real.rpow_mul hM.le, ← Real.rpow_mul hM.le, ← Real.rpow_add hM, ← Real.rpow_add hM,
    ← Real.rpow_sub hM]

theorem coeff_T (T c α β : ℝ) (hT : 0 < T) :
    coeff (T ^ c) T T T α β = T ^ (2 * c + α + β - 1) := by
  unfold coeff
  rw [← Real.rpow_two, ← Real.rpow_mul hT.le, ← Real.rpow_add hT, ← Real.rpow_add hT,
    ← Real.rpow_sub_one hT.ne']
  congr 1; ring

theorem lap_const {N : ℕ} (c : ℝ) (x : Space N) : lap (fun _ : Space N => c) x = 0 := by
  unfold lap; simp

end OMA.Helpers.LaneEmden409099

open OMA.Helpers.LaneEmden409099 OMA.S_mo_409099 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_409099.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N Ω u v p q s t h z r A B hr hA hB
    dsimp only
    intro x hx
    obtain ⟨hu, hv, e1, e2⟩ := h _ hx
    rw [lap_scaled, lap_scaled]
    simp only [scaled]
    rw [Real.div_rpow hu.le hA.le, Real.div_rpow hv.le hB.le, Real.div_rpow hu.le hA.le,
      Real.div_rpow hv.le hB.le]
    have hAp : 0 < A ^ p := Real.rpow_pos_of_pos hA p
    have hAs : 0 < A ^ s := Real.rpow_pos_of_pos hA s
    have hBq : 0 < B ^ q := Real.rpow_pos_of_pos hB q
    have hBt : 0 < B ^ t := Real.rpow_pos_of_pos hB t
    unfold coeff
    constructor
    · have : -lap u (zoom z r x) = u (zoom z r x) ^ p * v (zoom z r x) ^ q := e1
      field_simp
      linear_combination this
    · have : -lap v (zoom z r x) = u (zoom z r x) ^ s * v (zoom z r x) ^ t := e2
      field_simp
      linear_combination this
  · intro p q s t hst T hT hTt
    dsimp only
    have key : ∀ m, coeff (T m ^ (-(p + q - 1) / 2)) (T m) (T m) (T m) s t = T m ^ (s + t - (p + q)) := by
      intro m; rw [coeff_T _ _ _ _ (hT m)]; congr 1; ring
    refine ⟨fun m => ⟨?_, key m⟩, ?_⟩
    · rw [coeff_T _ _ _ _ (hT m)]
      rw [show 2 * (-(p + q - 1) / 2) + p + q - 1 = 0 by ring, Real.rpow_zero]
    · simp only [key]
      have hneg : 0 < (p + q) - (s + t) := by linarith
      have := (tendsto_rpow_neg_atTop hneg).comp hTt
      convert this using 2 with m
      simp only [Function.comp]; congr 1; ring
  · intro N p q hp
    refine ⟨fun _ => 0, fun _ => 1, by simp, fun x => ⟨le_refl _, zero_le_one, by simp, ?_, ?_⟩⟩
    · rw [lap_const, Real.zero_rpow (by linarith), Real.one_rpow]; simp
    · rw [lap_const]; simp
  · intro p q s t
    dsimp only
    intro hD M hM
    refine ⟨⟨?_, ?_⟩, fun ha hb u v hu hv => ?_⟩
    · rw [coeff_pow _ _ _ _ _ _ hM]
      rw [show -2 + 2 * (t - 1 - q) / ((p - 1) * (t - 1) - q * s) * p +
          2 * (p - 1 - s) / ((p - 1) * (t - 1) - q * s) * q -
          2 * (t - 1 - q) / ((p - 1) * (t - 1) - q * s) = 0 from by
        apply mul_right_cancel₀ hD
        have ha := div_mul_cancel₀ (2 * (t - 1 - q)) hD
        have hb := div_mul_cancel₀ (2 * (p - 1 - s)) hD
        linear_combination (p - 1) * ha + q * hb, Real.rpow_zero]
    · rw [coeff_pow _ _ _ _ _ _ hM]
      rw [show -2 + 2 * (t - 1 - q) / ((p - 1) * (t - 1) - q * s) * s +
          2 * (p - 1 - s) / ((p - 1) * (t - 1) - q * s) * t -
          2 * (p - 1 - s) / ((p - 1) * (t - 1) - q * s) = 0 from by
        apply mul_right_cancel₀ hD
        have ha := div_mul_cancel₀ (2 * (t - 1 - q)) hD
        have hb := div_mul_cancel₀ (2 * (p - 1 - s)) hD
        linear_combination s * ha + (t - 1) * hb, Real.rpow_zero]
    · have hMa : 0 ≤ M ^ (2 * (t - 1 - q) / ((p - 1) * (t - 1) - q * s)) := Real.rpow_nonneg hM.le _
      have hMb : 0 ≤ M ^ (2 * (p - 1 - s) / ((p - 1) * (t - 1) - q * s)) := Real.rpow_nonneg hM.le _
      rw [Real.div_rpow hu hMa, Real.div_rpow hv hMb, one_div, one_div,
        Real.rpow_rpow_inv hM.le ha.ne', Real.rpow_rpow_inv hM.le hb.ne', add_div]

