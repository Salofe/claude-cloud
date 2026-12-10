import OMAStatements.S_mo_244240
import Mathlib

/-!
Proof idea. Since l is nonzero, q is never 0, so the level set is closed (the energy is continuous
on the closed set where the angular momentum equals l). For E < 0: |q| <= 1/(-E), and
l^2 <= |q|^2 |p|^2 with |q| |p|^2 <= 2 gives |p| <= 2/|l|, so the set is bounded and hence compact.
For E >= 0 the points q = (R, 0), p = (sqrt(2E + 2/R - l^2/R^2), l/R) lie in the set for every
large R, so it is unbounded.
-/

namespace OMA.Helpers
open OMA.S_mo_244240

theorem mo244240_q_ne {E l : ℝ} (hl : l ≠ 0) (z : ℝ × ℝ × ℝ × ℝ)
    (hz : z.1 * z.2.2.2 - z.2.1 * z.2.2.1 = l) : 0 < z.1 ^ 2 + z.2.1 ^ 2 := by
  by_contra h
  push_neg at h
  have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2.1]
  have h2 : z.2.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2.1]
  rw [h1, h2] at hz; apply hl; rw [← hz]; ring

theorem mo244240_closed (E l : ℝ) (hl : l ≠ 0) : IsClosed (levelSet E l) := by
  set Sl := {z : ℝ × ℝ × ℝ × ℝ | z.1 * z.2.2.2 - z.2.1 * z.2.2.1 = l}
  have hS : IsClosed Sl := isClosed_eq (by fun_prop) continuous_const
  set f : ℝ × ℝ × ℝ × ℝ → ℝ := fun z =>
    (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / 2 - 1 / Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2)
  have hf : ContinuousOn f Sl := by
    apply ContinuousOn.sub (by fun_prop)
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro z hz
    exact (Real.sqrt_pos.mpr (mo244240_q_ne (E := E) hl z hz)).ne'
  have := hf.preimage_isClosed_of_isClosed hS (isClosed_singleton (x := E))
  convert this using 1
  ext z
  simp only [levelSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff, Sl, f]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩
    refine ⟨?_, h1, h2⟩
    have := mo244240_q_ne (E := E) hl z h2
    by_contra hc; push_neg at hc; rw [hc.1, hc.2] at this; norm_num at this

theorem mo244240_bounded (E l : ℝ) (hl : l ≠ 0) (hE : E < 0) :
    Bornology.IsBounded (levelSet E l) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max (1 / (-E)) (2 / |l|), fun z hz => ?_⟩
  obtain ⟨-, hen, hang⟩ := hz
  set Q := z.1 ^ 2 + z.2.1 ^ 2 with hQ
  set P := z.2.2.1 ^ 2 + z.2.2.2 ^ 2 with hP
  have hQpos : 0 < Q := mo244240_q_ne (E := E) hl z hang
  set s := Real.sqrt Q with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hQpos
  have hs2 : s ^ 2 = Q := Real.sq_sqrt hQpos.le
  have hPdef : P = 2 * E + 2 / s := by
    have : P / 2 - 1 / s = E := hen
    field_simp at this ⊢; linarith
  have hlag : l ^ 2 ≤ Q * P := by
    rw [← hang, hQ, hP]; nlinarith [sq_nonneg (z.1 * z.2.2.1 + z.2.1 * z.2.2.2)]
  have hPnn : 0 ≤ P := by positivity
  -- s ≤ 1/(-E)
  have hs_le : s ≤ 1 / (-E) := by
    rw [le_div_iff₀ (by linarith)]
    have : 0 ≤ 2 * E + 2 / s := hPdef ▸ hPnn
    have h3 : 0 ≤ 2 * E * s + 2 := by
      have := mul_nonneg this hspos.le
      rw [add_mul, div_mul_cancel₀ _ hspos.ne'] at this; linarith
    nlinarith
  -- P ≤ 4 / l^2
  have hl2 : 0 < l ^ 2 := by positivity
  have hP_lt : P ≤ 2 / s := by rw [hPdef]; linarith
  have hsP : s * P ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hP_lt hspos.le
    rwa [mul_div_cancel₀ _ hspos.ne'] at this
  have hP_bound : P ≤ 4 / l ^ 2 := by
    rw [le_div_iff₀ hl2]
    -- l^2 ≤ s^2 P and s P ≤ 2 give P l^2 ≤ P s^2 P ≤ ... use (sP)^2 ≤ 4 and l^2 P ≤ s^2 P^2
    have h1 : l ^ 2 * P ≤ (s * P) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hlag hPnn
      rw [← hs2] at this; nlinarith
    have h2 : (s * P) ^ 2 ≤ 4 := by nlinarith [mul_nonneg hspos.le hPnn]
    nlinarith
  have hQ_bound : Q ≤ (1 / (-E)) ^ 2 := by
    rw [← hs2]; exact pow_le_pow_left₀ hspos.le hs_le 2
  have habs : ∀ x M : ℝ, 0 ≤ M → x ^ 2 ≤ M ^ 2 → |x| ≤ M := fun x M hM h =>
    abs_le_of_sq_le_sq' h hM |>.elim (fun a b => abs_le.mpr ⟨a, b⟩)
  have hM1 : 0 ≤ 1 / (-E) := by apply div_nonneg <;> linarith
  have hM2 : 0 ≤ 2 / |l| := by positivity
  have b1 : |z.1| ≤ 1 / (-E) := habs _ _ hM1 (by nlinarith [sq_nonneg z.2.1])
  have b2 : |z.2.1| ≤ 1 / (-E) := habs _ _ hM1 (by nlinarith [sq_nonneg z.1])
  have hsq : (2 / |l|) ^ 2 = 4 / l ^ 2 := by rw [div_pow, sq_abs]; norm_num
  have b3 : |z.2.2.1| ≤ 2 / |l| := habs _ _ hM2 (by rw [hsq]; nlinarith [sq_nonneg z.2.2.2])
  have b4 : |z.2.2.2| ≤ 2 / |l| := habs _ _ hM2 (by rw [hsq]; nlinarith [sq_nonneg z.2.2.1])
  rw [Metric.mem_closedBall, dist_zero_right]
  simp only [Prod.norm_def, Real.norm_eq_abs]
  refine max_le (b1.trans (le_max_left _ _)) (max_le (b2.trans (le_max_left _ _))
    (max_le (b3.trans (le_max_right _ _)) (b4.trans (le_max_right _ _))))

theorem mo244240_main : type_of% @OMA.S_mo_244240.main := by
  intro E l hl
  constructor
  · intro hc
    by_contra hE
    push_neg at hE
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hc.isBounded
    set R := max (r + 1) (l ^ 2 + 1) with hRdef
    have hR1 : r + 1 ≤ R := le_max_left _ _
    have hR2 : l ^ 2 + 1 ≤ R := le_max_right _ _
    have hRpos : 0 < R := by nlinarith [sq_nonneg l]
    have hnn : 0 ≤ 2 * E + 2 / R - l ^ 2 / R ^ 2 := by
      have h1 : l ^ 2 / R ^ 2 ≤ 2 / R := by
        rw [div_le_div_iff₀ (by positivity) hRpos]
        nlinarith [sq_nonneg l]
      linarith
    set z : ℝ × ℝ × ℝ × ℝ := (R, 0, Real.sqrt (2 * E + 2 / R - l ^ 2 / R ^ 2), l / R)
    have hz : z ∈ levelSet E l := by
      refine ⟨Or.inl hRpos.ne', ?_, ?_⟩
      · show (Real.sqrt (2 * E + 2 / R - l ^ 2 / R ^ 2) ^ 2 + (l / R) ^ 2) / 2 -
          1 / Real.sqrt (R ^ 2 + 0 ^ 2) = E
        rw [Real.sq_sqrt hnn, zero_pow (by norm_num), add_zero, Real.sqrt_sq hRpos.le]
        field_simp
        ring
      · show R * (l / R) - 0 * Real.sqrt (2 * E + 2 / R - l ^ 2 / R ^ 2) = l
        rw [zero_mul, sub_zero]
        field_simp
    have := hr hz
    rw [Metric.mem_closedBall, dist_zero_right] at this
    have h1 := norm_fst_le z
    simp only [z, Real.norm_eq_abs, abs_of_pos hRpos] at h1
    linarith
  · intro hE
    exact Metric.isCompact_of_isClosed_isBounded (mo244240_closed E l hl)
      (mo244240_bounded E l hl hE)

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_244240.main := OMA.Helpers.mo244240_main
