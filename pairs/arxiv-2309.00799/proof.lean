import OMAStatements.S_arxiv_2309_00799
import Mathlib

/-! Algebraic verification of the four-line invariant for the conic Kahan map: the side lines
meet pairwise at the four listed points, the Cramer numerators and denominator vanish at the
(reflected) points, a step is solved explicitly by Cramer's rule, after which the invariance of
the line ratio is a rational identity, and two explicit points separate the ratio. -/

namespace OMA.Helpers.ConicKahan

open OMA.S_arxiv_2309_00799

theorem sub_ne (w : ℂ) (hw : w ^ 2 ≠ 1) : w - 1 ≠ 0 := by
  intro h; apply hw; have : w = 1 := by linear_combination h
  subst this; ring

theorem add_ne (w : ℂ) (hw : w ^ 2 ≠ 1) : w + 1 ≠ 0 := by
  intro h; apply hw; have : w = -1 := by linear_combination h
  subst this; ring

theorem step_solve (w : ℂ) (p q : Point) (h : Step w p q) :
    q.1 * forwardDen w p = forwardNumZ w p ∧ q.2 * forwardDen w p = forwardNumU w p := by
  obtain ⟨h1, h2⟩ := h
  simp only [forwardDen, forwardNumZ, forwardNumU]
  constructor
  · linear_combination h1 + p.1 * h2
  · linear_combination (2 * p.1 - w) * h1 + (1 - p.2) * h2

end OMA.Helpers.ConicKahan

open OMA.S_arxiv_2309_00799 OMA.Helpers.ConicKahan in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_00799.main := by
  intro w hw
  have hm := sub_ne w hw
  have hp := add_ne w hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨z, u⟩
    simp only [line12, line23, line34, line41, Prod.mk.injEq]
    refine ⟨⟨fun ⟨h1, h2⟩ => ?_, fun ⟨e1, e2⟩ => ?_⟩, ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨e1, e2⟩ => ?_⟩,
      ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨e1, e2⟩ => ?_⟩, ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨e1, e2⟩ => ?_⟩⟩
    · have hz : (w - 1) * (z + 1) = 0 := by linear_combination h1 - h2
      have hz' : z = -1 := by
        rcases mul_eq_zero.mp hz with h | h
        · exact absurd h hm
        · linear_combination h
      exact ⟨hz', by linear_combination h2 - hz'⟩
    · subst e1 e2; constructor <;> ring
    · have hz : (w + 1) * (z - 1) = 0 := by linear_combination h1 - h2
      have hz' : z = 1 := by
        rcases mul_eq_zero.mp hz with h | h
        · exact absurd h hp
        · linear_combination h
      exact ⟨hz', by linear_combination h1 - hz'⟩
    · subst e1 e2; constructor <;> ring
    · have hz : (w - 1) * (z + 1) = 0 := by linear_combination h2 - h1
      have hz' : z = -1 := by
        rcases mul_eq_zero.mp hz with h | h
        · exact absurd h hm
        · linear_combination h
      exact ⟨hz', by linear_combination h2 + hz'⟩
    · subst e1 e2; constructor <;> ring
    · have hz : (w + 1) * (z - 1) = 0 := by linear_combination h2 - h1
      have hz' : z = 1 := by
        rcases mul_eq_zero.mp hz with h | h
        · exact absurd h hp
        · linear_combination h
      exact ⟨hz', by linear_combination h1 + hz'⟩
    · subst e1 e2; constructor <;> ring
  · simp only [Indeterminate, forwardDen, forwardNumZ, forwardNumU]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> ring
  · rintro ⟨z, u⟩ ⟨Z, U⟩ hs hd hp1 hq1
    obtain ⟨hZ, hU⟩ := step_solve w (z, u) (Z, U) hs
    simp only [forwardDen, forwardNumZ, forwardNumU] at hZ hU hd
    simp only [lineRatio, lineDen, line12, line23, line34, line41] at hp1 hq1 ⊢
    rw [div_eq_div_iff hq1 hp1]
    have key : (1 - u + w * z - 2 * z ^ 2) ^ 2 *
        ((U + Z - w) * (U - Z + w) * ((u - w * z + 1) * (u + w * z - 1)) -
          (u + z - w) * (u - z + w) * ((U - w * Z + 1) * (U + w * Z - 1))) = 0 := by
      linear_combination (-Z*u^3*w^2 + Z*u^3 + Z*u^2*w^3*z - 2*Z*u^2*w^2*z^2 + Z*u^2*w^2 - Z*u^2*w*z + 2*Z*u^2*z^2 - Z*u^2 + Z*u*w^4 - 2*Z*u*w^3*z + 2*Z*u*w*z - Z*u - Z*w^5*z + 4*Z*w^4*z^2 - Z*w^4 - 4*Z*w^3*z^3 + 2*Z*w^3*z - 2*Z*w^2*z^2 + 4*Z*w*z^3 - Z*w*z - 2*Z*z^2 + Z + u^3*w^2*z - u^3*z - u^2*w^3*z^2 + u^2*w^2*z + u^2*w*z^2 - u^2*z - u*w^4*z + 4*u*w^3*z^2 - 2*u*w^3 - 4*u*w*z^2 + 2*u*w + u*z + w^5*z^2 - 4*w^4*z^3 + w^4*z + 4*w^3*z^4 - 4*w^3*z^2 + 2*w^3 + 4*w^2*z^3 - 2*w^2*z - 4*w*z^4 + 3*w*z^2 - 2*w + z) * hZ + (U*u*w^2*z^2 - U*u*w^2 - U*u*z^2 + U*u - U*w^3*z^3 + U*w^3*z + 2*U*w^2*z^4 - 3*U*w^2*z^2 + U*w^2 + U*w*z^3 - U*w*z - 2*U*z^4 + 3*U*z^2 - U + u^2*w^2*z^2 - u^2*w^2 - u^2*z^2 + u^2 - u*w^3*z^3 + u*w^3*z - u*w^2*z^2 + u*w^2 + u*w*z^3 - u*w*z + u*z^2 - u + 2*w^3*z^3 - 2*w^3*z - 2*w^2*z^4 + 2*w^2*z^2 - 2*w*z^3 + 2*w*z + 2*z^4 - 2*z^2) * hU
    rcases mul_eq_zero.mp key with h | h
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) hd
    · linear_combination h
  · refine ⟨(0, 0), (0, 2), ?_, ?_, ?_⟩
    · simp [lineDen, line23, line41]
    · simp only [lineDen, line23, line41]; norm_num
    · simp only [lineRatio, lineDen, line12, line23, line34, line41]
      intro h
      apply hw
      have h' : (0 + 0 - w) * (0 - 0 + w) / ((0 - w * 0 + 1) * (0 + w * 0 - 1)) =
          (2 + 0 - w) * (2 - 0 + w) / ((2 - w * 0 + 1) * (2 + w * 0 - 1)) := h
      norm_num at h'
      linear_combination (3 / 4 : ℂ) * h'
