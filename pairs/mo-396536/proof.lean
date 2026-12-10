import OMAStatements.S_mo_396536
import Mathlib

namespace OMA.Helpers.Mo396536
open MeasureTheory ProbabilityTheory

theorem lpNorm_id_pos (p : NNReal) (hp : 0 < p) :
    0 < lpNorm (id : ℝ → ℝ) (p : ENNReal) (gaussianReal 0 1) := by
  rcases (lpNorm_nonneg (f := (id : ℝ → ℝ)) (p := (p : ENNReal)) (μ := gaussianReal 0 1)).lt_or_eq
    with h | h
  · exact h
  · exfalso
    have hz := (lpNorm_eq_zero (memLp_id_gaussianReal p) (by exact_mod_cast hp.ne')).mp h.symm
    have hne : ∀ᵐ x ∂(gaussianReal 0 1), x ≠ (0 : ℝ) := by
      have h0 : gaussianReal 0 1 {(0 : ℝ)} = 0 :=
        gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)
      rw [ae_iff]
      simpa using h0
    obtain ⟨x, hx1, hx2⟩ := (hz.and hne).exists
    exact hx2 hx1

end OMA.Helpers.Mo396536

open OMA.Helpers.Mo396536 MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_396536.main := by
  intro p hp ⟨C, hC⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans hp)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp
    linarith
  set a := lpNorm (id : ℝ → ℝ) (p : ENNReal) (gaussianReal 0 1) with ha
  have ha0 : 0 < a := lpNorm_id_pos p (zero_lt_one.trans hp)
  have key : ∀ l : ℝ, 0 < l → l * a ≤ C * l ^ (p : ℝ) := by
    intro l hl
    have hfun : (fun x : ℝ => x * (fun _ : ℝ => l) x - deriv (fun _ : ℝ => l) x) = l • (id : ℝ → ℝ) := by
      funext x; simp [mul_comm]
    have hd : deriv (fun _ : ℝ => l) = fun _ => (0 : ℝ) := by funext x; simp
    have := hC (fun _ => l) contDiff_const (memLp_const l) (by rw [hd]; exact memLp_const 0)
      (by rw [hfun]; exact (memLp_id_gaussianReal p).const_smul l)
    rw [hfun, lpNorm_const_smul, hd] at this
    simp only [norm_zero, Real.zero_rpow hp0.ne', integral_const, smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos hl, probReal_univ, one_mul, add_zero] at this
    have hnn : ((‖l‖₊ : NNReal) : ℝ) = l := by simp [abs_of_pos hl]
    rw [hnn] at this
    exact this
  rcases le_or_gt C 0 with hC0 | hC0
  · have := key 1 one_pos
    rw [Real.one_rpow, one_mul, mul_one] at this
    linarith
  · set l := (a / (2 * C)) ^ (1 / ((p : ℝ) - 1)) with hl
    have hb : 0 < a / (2 * C) := by positivity
    have hl0 : 0 < l := Real.rpow_pos_of_pos hb _
    have hlp : l ^ ((p : ℝ) - 1) = a / (2 * C) := by
      rw [hl, ← Real.rpow_mul hb.le, one_div, inv_mul_cancel₀ hp1.ne', Real.rpow_one]
    have hsplit : l ^ (p : ℝ) = l * l ^ ((p : ℝ) - 1) := by
      conv_lhs => rw [show (p : ℝ) = 1 + ((p : ℝ) - 1) by ring]
      rw [Real.rpow_add hl0, Real.rpow_one]
    have := key l hl0
    rw [hsplit, hlp] at this
    have e : C * (l * (a / (2 * C))) = l * a / 2 := by field_simp
    rw [e] at this
    nlinarith
