import OMAStatements.S_mo_277841
import Mathlib

/-! A jumping family: `P 0` is the uniform law on `[0,1]` and `P t` (`t ≠ 0`) the uniform law
on `[1,2]`. For any `D` with `D (P 0) (P 0) = 0 ≠ D (P 1) (P 0) =: c`, the map
`t ↦ D (P t) (P 0)` is `0` at `0` and `c` elsewhere: not continuous at `0`, and
`g t - a t - b t²` tends to `c ≠ 0` on the punctured neighbourhood, so it is not `o(t²)`. -/

namespace OMA.Helpers

open MeasureTheory Filter Asymptotics
open scoped Topology

noncomputable def jump277841 (t : ℝ) : Measure ℝ :=
  if t = 0 then volume.restrict (Set.Icc (0 : ℝ) 1) else volume.restrict (Set.Icc (1 : ℝ) 2)

theorem jump277841_prob (t : ℝ) : IsProbabilityMeasure (jump277841 t) := by
  unfold jump277841
  split_ifs
  · constructor; simp
  · constructor; simp; norm_num

theorem jump277841_ne : jump277841 1 ≠ jump277841 0 := by
  intro h
  have := congrArg (fun μ : Measure ℝ => μ (Set.Icc (0 : ℝ) 1)) h
  simp only [jump277841, one_ne_zero, if_false, if_true] at this
  rw [Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc,
    Set.Icc_inter_Icc] at this
  norm_num at this

theorem jump277841_punct {g : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) (hg0 : g 0 = 0)
    (hg : ∀ t, t ≠ 0 → g t = c) :
    ¬ ContinuousAt g 0 ∧ ¬ ∃ a b : ℝ,
      (fun t : ℝ => g t - g 0 - (a * t + b * t ^ 2)) =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ 2) := by
  have hev : (fun t => g t) =ᶠ[𝓝[≠] (0:ℝ)] fun _ => c :=
    eventually_nhdsWithin_of_forall fun t ht => hg t ht
  constructor
  · intro hcont
    have h1 : Tendsto g (𝓝[≠] (0:ℝ)) (𝓝 (g 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto g (𝓝[≠] (0:ℝ)) (𝓝 c) := tendsto_const_nhds.congr' hev.symm
    have := tendsto_nhds_unique h1 h2
    exact hc (by rw [← this, hg0])
  · rintro ⟨a, b, ho⟩
    have ht2 : Tendsto (fun t : ℝ => t ^ 2) (𝓝 (0:ℝ)) (𝓝 0) := by
      have := ((continuous_pow 2).tendsto (0:ℝ)); simpa using this
    have h0 := (ho.trans_tendsto ht2).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    have hpoly : Tendsto (fun t : ℝ => a * t + b * t ^ 2) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => a * t + b * t ^ 2) (𝓝 (0:ℝ)) (𝓝 (a * 0 + b * 0 ^ 2)) :=
        ((continuous_const.mul continuous_id).add
          (continuous_const.mul (continuous_pow 2))).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have hsum := h0.add hpoly
    simp only [zero_add] at hsum
    have h2 : Tendsto (fun t => g t - g 0 - (a * t + b * t ^ 2) + (a * t + b * t ^ 2))
        (𝓝[≠] (0:ℝ)) (𝓝 c) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with t ht
      rw [ht, hg0]; ring
    exact hc (tendsto_nhds_unique h2 hsum)

end OMA.Helpers

open OMA.Helpers MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_277841.main := by
  refine ⟨jump277841, fun t => ⟨jump277841_prob t, ?_, ?_⟩, jump277841_ne, ?_⟩
  · unfold jump277841; split_ifs <;> exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  · unfold jump277841
    split_ifs
    · rw [Measure.restrict_apply measurableSet_Icc.compl]
      have : (Set.Icc (0:ℝ) 3)ᶜ ∩ Set.Icc 0 1 = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx => hx.1 ⟨hx.2.1, by linarith [hx.2.2]⟩
      rw [this, measure_empty]
    · rw [Measure.restrict_apply measurableSet_Icc.compl]
      have : (Set.Icc (0:ℝ) 3)ᶜ ∩ Set.Icc 1 2 = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx => hx.1 ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
      rw [this, measure_empty]
  · intro D hD0 hD1
    have hpt : ∀ t : ℝ, t ≠ 0 → jump277841 t = jump277841 1 := by
      intro t ht; simp [jump277841, ht]
    refine jump277841_punct (g := fun t => D (jump277841 t) (jump277841 0)) hD1 hD0 ?_
    intro t ht; show D _ _ = _; rw [hpt t ht]
