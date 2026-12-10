import OMAStatements.S_mo_362481
import Mathlib

/-! Counterexample: `P 0` is the identity kernel and `P t` for `t > 0` is the deterministic kernel
of `x ↦ |x|`. Since `|·|` is idempotent this is a Markov semigroup. For `φ = sin` (bounded,
1-Lipschitz, differentiable) the transition expectation at time `1` is `sin |x|`, which is not
differentiable at `0`: it is even, so its derivative there would vanish, while on `(0, ∞)` it agrees
with `sin`, whose derivative at `0` is `1`. -/

open ProbabilityTheory MeasureTheory
open scoped NNReal

namespace OMA.Helpers

noncomputable def P362481 (t : ℝ≥0) : Kernel ℝ ℝ := by
  classical
  exact if t = 0 then Kernel.id else Kernel.deterministic (fun x : ℝ => |x|) measurable_abs

theorem markov362481 (t : ℝ≥0) : IsMarkovKernel (P362481 t) := by
  unfold P362481
  split_ifs <;> infer_instance

theorem semigroup362481 (s t : ℝ≥0) : P362481 (s + t) = (P362481 s).comp (P362481 t) := by
  unfold P362481
  by_cases hs : s = 0
  · subst hs; simp
  by_cases ht : t = 0
  · subst ht; simp [hs]
  have hst : s + t ≠ 0 := by
    intro h; exact hs (le_antisymm (h ▸ le_self_add) bot_le)
  rw [if_neg hst, if_neg hs, if_neg ht,
    Kernel.deterministic_comp_deterministic measurable_abs measurable_abs]
  congr 1
  funext x
  simp [Function.comp, abs_abs]

theorem not_diff362481 : ¬ DifferentiableAt ℝ (fun x : ℝ => Real.sin |x|) 0 := by
  intro h
  have hd := h.hasDerivAt
  set d := deriv (fun x : ℝ => Real.sin |x|) 0
  have h1 : HasDerivWithinAt (fun x : ℝ => Real.sin |x|) 1 (Set.Ioi 0) 0 := by
    have hs : HasDerivWithinAt Real.sin 1 (Set.Ioi 0) 0 := by
      simpa using (Real.hasDerivAt_sin 0).hasDerivWithinAt
    refine hs.congr (fun x hx => ?_) (by simp)
    simp [abs_of_pos (show (0 : ℝ) < x from hx)]
  have h2 : HasDerivWithinAt (fun x : ℝ => Real.sin |x|) (-1) (Set.Iio 0) 0 := by
    have hs : HasDerivAt (fun x : ℝ => Real.sin (-x)) (Real.cos (-0) * (-1)) 0 :=
      (Real.hasDerivAt_sin (-0)).comp 0 (hasDerivAt_neg 0)
    simp only [neg_zero, Real.cos_zero, one_mul] at hs
    refine hs.hasDerivWithinAt.congr (fun x hx => ?_) (by simp)
    simp [abs_of_neg (show x < (0 : ℝ) from hx)]
  have e1 := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt h1
  have e2 := (uniqueDiffWithinAt_Iio (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt h2
  linarith

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362481.main) := by
  intro h
  have := h OMA.Helpers.P362481 OMA.Helpers.markov362481
    (by unfold OMA.Helpers.P362481; simp) OMA.Helpers.semigroup362481 Real.sin
    ⟨1, fun x => Real.abs_sin_le_one x⟩ ⟨1, Real.lipschitzWith_sin⟩ Real.differentiable_sin
    1 one_pos
  have e : (fun x => ∫ y, Real.sin y ∂(OMA.Helpers.P362481 1 x)) = fun x => Real.sin |x| := by
    funext x
    unfold OMA.Helpers.P362481
    rw [if_neg one_ne_zero, Kernel.deterministic_apply, integral_dirac]
  rw [e] at this
  exact OMA.Helpers.not_diff362481 (this 0)
