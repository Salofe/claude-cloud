import OMAStatements.S_mo_261512
import Mathlib

/-! Counterexample `a = 1`, `b = 4`, so `√(ab) = 2`. The a.e. equation forces `g = 2` on `E` and
`g = 1/2` off `E`, hence `∫ g = 2 · 1/2 + 1/2 · 1/2 = 5/4 ≠ 1` (in dimension one the effective
coefficient is the harmonic, not the geometric, mean). -/

open MeasureTheory Set OMA.S_mo_261512

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261512.main) := by
  intro h
  obtain ⟨E, hE, hE1, hE2, g, hg, hae⟩ := h 1 4 one_pos (by norm_num)
  have hsq : Real.sqrt (1 * 4) = 2 := by
    rw [show (1 : ℝ) * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  classical
  have hfin : ∀ s : Set ℝ, cell s ≠ ⊤ := by
    intro s
    unfold cell
    rw [Measure.restrict_apply' measurableSet_Ico]
    exact ne_top_of_le_ne_top (by simp) (measure_mono inter_subset_right)
  have hae' : g =ᵐ[cell] E.piecewise (fun _ => (2 : ℝ)) (fun _ => (1 / 2 : ℝ)) := by
    filter_upwards [hae] with x hx
    rw [hsq] at hx
    by_cases hxE : x ∈ E
    · rw [if_pos hxE] at hx; simp [Set.piecewise, hxE]; linarith
    · rw [if_neg hxE] at hx; simp [Set.piecewise, hxE]; linarith
  rw [integral_congr_ae hae', integral_piecewise hE (integrableOn_const (hfin E))
    (integrableOn_const (hfin Eᶜ)), setIntegral_const, setIntegral_const, hE1, hE2] at hg
  norm_num at hg
