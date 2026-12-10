import OMAStatements.S_arxiv_2610_19585

/-!
Numeric core of the remark on Zalgaller's curve: with a = 0.761337, b = 0.064738, c = 0.794982 and
t = (a - b) / √(4a² - 1), check c + t > 1.4016 and 0.9911021 < (c + t)/√2 < 0.991103.

The square root √(4a² - 1) = √1.318536110276 lies in (1.148275276, 1.148275277) and √2 lies in
(1.4142135623, 1.4142135624). Each is certified by squaring. The bounds on t = 0.696599/√(...)
follow by clearing the denominator. The final inequalities are linear in t and √2.
-/

namespace OMA.Helpers

theorem zalgaller_sqrt_lo : (1.148275276 : ℝ) < Real.sqrt (4 * (0.761337 : ℝ) ^ 2 - 1) :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

theorem zalgaller_sqrt_hi : Real.sqrt (4 * (0.761337 : ℝ) ^ 2 - 1) < 1.148275277 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem zalgaller_sqrt2_lo : (1.4142135623 : ℝ) < Real.sqrt 2 :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

theorem zalgaller_sqrt2_hi : Real.sqrt 2 < 1.4142135624 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem zalgaller_t_lo :
    (0.6066480868 : ℝ) < ((0.761337 : ℝ) - 0.064738) / Real.sqrt (4 * (0.761337 : ℝ) ^ 2 - 1) := by
  have hs := zalgaller_sqrt_hi
  have hpos : 0 < Real.sqrt (4 * (0.761337 : ℝ) ^ 2 - 1) := lt_trans (by norm_num) zalgaller_sqrt_lo
  rw [lt_div_iff₀ hpos]
  nlinarith

theorem zalgaller_t_hi :
    ((0.761337 : ℝ) - 0.064738) / Real.sqrt (4 * (0.761337 : ℝ) ^ 2 - 1) < 0.6066480875 := by
  have hs := zalgaller_sqrt_lo
  have hpos : 0 < Real.sqrt (4 * (0.761337 : ℝ) ^ 2 - 1) := lt_trans (by norm_num) hs
  rw [div_lt_iff₀ hpos]
  nlinarith

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_19585.main := by
  intro a b c t
  have ht1 : (0.6066480868 : ℝ) < t := OMA.Helpers.zalgaller_t_lo
  have ht2 : t < 0.6066480875 := OMA.Helpers.zalgaller_t_hi
  have hr1 := OMA.Helpers.zalgaller_sqrt2_lo
  have hr2 := OMA.Helpers.zalgaller_sqrt2_hi
  have hr : 0 < Real.sqrt 2 := lt_trans (by norm_num) hr1
  have hc : c = 0.794982 := rfl
  refine ⟨by rw [hc]; linarith, ?_, ?_⟩
  · rw [lt_div_iff₀ hr, hc]
    nlinarith
  · rw [div_lt_iff₀ hr, hc]
    nlinarith
