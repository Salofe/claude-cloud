import OMAStatements.S_mo_331760
import Mathlib

/-! Take `P x = 2x` and `Q x = 2x` for `x > 1/2`, `Q x = 2x - 1` otherwise; every claim is then an elementary
inequality or identity. -/

theorem OMA.solution : type_of% @OMA.S_mo_331760.main := by
  refine ⟨fun x => 2 * x, fun x => if 1/2 < x then 2 * x else 2 * x - 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    refine ⟨by positivity, by ring⟩
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    simp only [if_pos h0]
    refine ⟨by linarith, by ring, by nlinarith, trivial⟩
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    have hn : ¬ (1/2 : ℝ) < x := by linarith
    simp only [if_neg hn]
    refine ⟨by linarith, by ring, by nlinarith, by intro h; linarith⟩
  · exact Set.Ioo_infinite (by norm_num)
  · intro a ha b hb hab
    obtain ⟨ha0, _⟩ := ha
    obtain ⟨hb0, _⟩ := hb
    simp only at hab
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
