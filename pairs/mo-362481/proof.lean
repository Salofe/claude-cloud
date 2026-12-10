import OMAStatements.S_mo_362481
import Mathlib

namespace OMA.Helpers

open ProbabilityTheory MeasureTheory
open scoped NNReal

/-- A piecewise-linear homeomorphism of `ℝ` with a kink at `0`. -/
noncomputable def m362h (x : ℝ) : ℝ := if x ≤ 0 then x else 2 * x
/-- Its inverse. -/
noncomputable def m362k (y : ℝ) : ℝ := if y ≤ 0 then y else y / 2

theorem m362_hk (y : ℝ) : m362h (m362k y) = y := by
  unfold m362h m362k
  by_cases hy : y ≤ 0
  · simp [hy]
  · have : ¬ y / 2 ≤ 0 := by intro h; apply hy; linarith
    simp [hy, this]; ring

theorem m362_kh (x : ℝ) : m362k (m362h x) = x := by
  unfold m362h m362k
  by_cases hx : x ≤ 0
  · simp [hx]
  · have : ¬ 2 * x ≤ 0 := by intro h; apply hx; linarith
    simp [hx, this]

theorem m362h_meas : Measurable m362h :=
  Measurable.ite measurableSet_Iic measurable_id (measurable_id.const_mul 2)

theorem m362k_meas : Measurable m362k :=
  Measurable.ite measurableSet_Iic measurable_id (measurable_id.div_const 2)

/-- The conjugated translation flow. -/
noncomputable def m362F (t : ℝ≥0) (x : ℝ) : ℝ := m362k (m362h x + t)

theorem m362F_meas (t : ℝ≥0) : Measurable (m362F t) :=
  m362k_meas.comp (m362h_meas.add_const _)

/-- The deterministic Markov semigroup. -/
noncomputable def m362P (t : ℝ≥0) : Kernel ℝ ℝ := Kernel.deterministic (m362F t) (m362F_meas t)

end OMA.Helpers

open OMA.Helpers ProbabilityTheory MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362481.main) := by
  intro h
  have hP0 : m362P 0 = Kernel.id := by
    ext x : 1
    simp [m362P, Kernel.id, Kernel.deterministic_apply, m362F, m362_kh]
  have hcomp : ∀ s t, m362P (s + t) = (m362P s).comp (m362P t) := by
    intro s t
    rw [m362P, m362P, m362P, Kernel.deterministic_comp_deterministic]
    congr 1
    funext x
    simp only [m362F, Function.comp_apply, m362_hk, NNReal.coe_add]
    ring_nf
  have hd := h m362P (fun t => by unfold m362P; infer_instance) hP0 hcomp Real.sin
    ⟨1, fun x => Real.abs_sin_le_one x⟩ ⟨1, Real.lipschitzWith_sin⟩ Real.differentiable_sin 1
    one_pos (-1)
  have hG : (fun x => ∫ y, Real.sin y ∂(m362P 1 x)) = fun x => Real.sin (m362F 1 x) := by
    funext x
    simp [m362P, Kernel.deterministic_apply, integral_dirac]
  rw [hG] at hd
  -- left piece: on [-2, -1], F 1 x = x + 1
  have hL : HasDerivWithinAt (fun x => Real.sin (m362F 1 x)) 1 (Set.Icc (-2) (-1)) (-1) := by
    have hbase : HasDerivAt (fun x : ℝ => Real.sin (x + 1)) 1 (-1) := by
      have := ((hasDerivAt_id (-1 : ℝ)).add_const 1).sin
      simpa using this
    refine hbase.hasDerivWithinAt.congr (fun x hx => ?_) (by simp [m362F, m362h, m362k])
    have hx0 : x ≤ 0 := by linarith [hx.2]
    have hx1 : x + 1 ≤ 0 := by linarith [hx.2]
    simp [m362F, m362h, m362k, hx0, hx1]
  have hR : HasDerivWithinAt (fun x => Real.sin (m362F 1 x)) (1 / 2) (Set.Icc (-1) 0) (-1) := by
    have hbase : HasDerivAt (fun x : ℝ => Real.sin ((x + 1) / 2)) (1 / 2) (-1) := by
      have := (((hasDerivAt_id (-1 : ℝ)).add_const 1).div_const 2).sin
      simpa using this
    refine hbase.hasDerivWithinAt.congr (fun x hx => ?_) (by simp [m362F, m362h, m362k])
    have hx0 : x ≤ 0 := hx.2
    by_cases hx1 : x + 1 ≤ 0
    · have : x + 1 = 0 := by linarith [hx.1]
      simp [m362F, m362h, m362k, hx0, hx1, this]
    · simp [m362F, m362h, m362k, hx0, hx1]
  have hA := hd.hasDerivAt
  have e1 := (uniqueDiffOn_Icc (by norm_num : (-2 : ℝ) < -1) (-1) ⟨by norm_num, le_rfl⟩).eq_deriv
    _ hA.hasDerivWithinAt hL
  have e2 := (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) (-1) ⟨le_rfl, by norm_num⟩).eq_deriv
    _ hA.hasDerivWithinAt hR
  rw [e1] at e2
  norm_num at e2
