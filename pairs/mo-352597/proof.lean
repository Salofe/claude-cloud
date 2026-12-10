import OMAStatements.S_mo_352597
import Mathlib

/-!
Proof for mo-352597. The sign pattern of the walk is a measurable map to a finite type,
each region is the preimage of one pattern, and a walk has no crossings exactly when its
pattern has none. So the no-crossing set is a finite disjoint union of regions and its
measure is the sum of their measures.
-/

namespace OMA.Helpers
open OMA.S_mo_352597 MeasureTheory

theorem signAt0_352597 (z : ℝ) : signAt z = 0 ↔ z < 0 := by
  unfold signAt; split_ifs with h1 h2 <;> simp_all [Fin.ext_iff] <;> linarith

theorem signAt2_352597 (z : ℝ) : signAt z = 2 ↔ 0 < z := by
  unfold signAt; split_ifs with h1 h2 <;> simp_all [Fin.ext_iff] <;> linarith

noncomputable def sig352597 (n : ℕ) (x : Fin n → ℝ) : Fin (n + 1) → Fin 3 :=
  fun j => signAt (walkValue x j)

theorem sig352597_meas (n : ℕ) : Measurable (sig352597 n) := by
  apply measurable_pi_lambda
  intro j
  have hw : Measurable (fun x : Fin n → ℝ => walkValue x j) := by
    unfold walkValue
    refine Finset.measurable_sum _ (fun i _ => ?_)
    split_ifs
    · exact measurable_pi_apply i
    · exact measurable_const
  have hs : Measurable signAt := by
    unfold signAt
    refine Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  exact hs.comp hw

end OMA.Helpers

open OMA.Helpers OMA.S_mo_352597 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_352597.main := by
  classical
  intro n m
  have hreg : ∀ s, region s = sig352597 n ⁻¹' {s} := by
    intro s; ext x; simp [region, sig352597, funext_iff]
  have hset : noCrossings (n := n) m =
      ⋃ s ∈ Finset.univ.filter (fun s => ¬ hasCrossings m s), region s := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop, hreg,
      Set.mem_preimage, Set.mem_singleton_iff, exists_eq_right']
    simp only [noCrossings, hasCrossings, Set.mem_ofPred_eq, sig352597, signAt0_352597,
      signAt2_352597]
  unfold regionSum
  rw [hset]
  convert measure_biUnion_finset (μ := walkLaw n) ?_ ?_
  · intro s _ t _ hst
    rw [Function.onFun, hreg, hreg]
    exact Disjoint.preimage _ (Set.disjoint_singleton.mpr hst)
  · intro s _
    rw [hreg]
    exact sig352597_meas n (measurableSet_singleton s)
