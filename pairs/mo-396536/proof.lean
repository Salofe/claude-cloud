import OMAStatements.S_mo_396536
import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.Helpers

theorem mo396536_pos (p : NNReal) (hp : 1 < p) :
    0 < lpNorm (id : ℝ → ℝ) (p : ENNReal) (gaussianReal 0 1) := by
  have hm : MemLp (id : ℝ → ℝ) (p : ENNReal) (gaussianReal 0 1) := memLp_id_gaussianReal p
  rcases (lpNorm_nonneg (f := (id : ℝ → ℝ)) (p := (p : ENNReal)) (μ := gaussianReal 0 1)).lt_or_eq
    with h | h
  · exact h
  · exfalso
    have hp0 : (p : ENNReal) ≠ 0 := by
      have : (0 : NNReal) < p := lt_trans zero_lt_one hp
      exact_mod_cast this.ne'
    have hz := (lpNorm_eq_zero hm hp0).mp h.symm
    have hns := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have h1 : gaussianReal 0 1 {x : ℝ | ¬ (id x = (0 : ℝ → ℝ) x)} = 0 := ae_iff.mp hz
    have h2 : {x : ℝ | ¬ (id x = (0 : ℝ → ℝ) x)} = {0}ᶜ := by ext x; simp
    rw [h2, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _),
      hns.measure_singleton, measure_univ] at h1
    simp at h1

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_396536.main := by
  intro p hp ⟨C, hC⟩
  set L := lpNorm (id : ℝ → ℝ) (p : ENNReal) (gaussianReal 0 1) with hL
  have hLpos : 0 < L := mo396536_pos p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have key : ∀ l : ℝ, 0 < l → l * L ≤ C * l ^ (p : ℝ) := by
    intro l hl
    have hd : deriv (fun _ : ℝ => l) = fun _ => 0 := by funext x; exact deriv_const x l
    have h := hC (fun _ => l) contDiff_const (memLp_const l) (by rw [hd]; exact memLp_const 0)
      (by
        rw [hd]
        have : (fun x : ℝ => x * l - (fun _ : ℝ => (0 : ℝ)) x) = l • (id : ℝ → ℝ) := by
          funext x; simp [mul_comm]
        rw [this]
        exact (memLp_id_gaussianReal p).const_smul l)
    have e1 : (fun x : ℝ => x * l - deriv (fun _ : ℝ => l) x) = l • (id : ℝ → ℝ) := by
      rw [hd]; funext x; simp [mul_comm]
    rw [e1, lpNorm_const_smul, hd] at h
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    simp only [norm_zero, Real.zero_rpow hp0, integral_zero, add_zero, integral_const,
      measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, Measure.real] at h
    rw [Real.norm_of_nonneg hl.le] at h
    have hnn : ((‖l‖₊ : NNReal) : ℝ) = l := by
      rw [coe_nnnorm, Real.norm_of_nonneg hl.le]
    rw [hnn] at h
    exact h
  rcases le_or_gt C 0 with hC0 | hC0
  · have := key 1 one_pos
    rw [Real.one_rpow] at this
    nlinarith
  · set q : ℝ := (p : ℝ) - 1 with hq
    have hqpos : 0 < q := by linarith
    set l : ℝ := (L / (2 * C)) ^ q⁻¹ with hldef
    have hbase : 0 < L / (2 * C) := by positivity
    have hl : 0 < l := Real.rpow_pos_of_pos hbase _
    have hlq : l ^ q = L / (2 * C) := Real.rpow_inv_rpow hbase.le hqpos.ne'
    have hlp : l ^ (p : ℝ) = l * l ^ q := by
      rw [show (p : ℝ) = 1 + q by rw [hq]; ring, Real.rpow_add hl, Real.rpow_one]
    have := key l hl
    rw [hlp, hlq] at this
    have h2 : C * (l * (L / (2 * C))) = l * L / 2 := by field_simp
    rw [h2] at this
    nlinarith
