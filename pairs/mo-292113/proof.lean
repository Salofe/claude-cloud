import OMAStatements.S_mo_292113
import Mathlib

/-!
Proof for mo-292113. In dimension zero the cut set is everything or nothing according to
the sign of s, and the zero-dimensional volume is a Dirac mass. In dimension n+1 we split
off the first coordinate with the measure-preserving equivalence piFinSuccAbove, write the
cut set as the preimage of a closed set in the product, and apply Measure.prod_apply; the
slice over t is the n-dimensional cut set with squared radius s - (t - x 0)^2 when t lies
in the unit interval, and empty otherwise.
-/

open Set MeasureTheory OMA.S_mo_292113 in
theorem OMA.solution : type_of% @OMA.S_mo_292113.main := by
  constructor
  · intro s x
    have hc : cut 0 s x = if 0 ≤ s then Set.univ else ∅ := by
      ext z; split_ifs with h <;> simp [cut, h]
    unfold cutVolume
    rw [hc]
    split_ifs
    · rw [MeasureTheory.volume_pi, Measure.pi_of_empty]; simp
    · simp
  · intro n s x
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let T : Set (ℝ × (Fin n → ℝ)) := {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ (∀ i, p.2 i ∈ Icc (0 : ℝ) 1) ∧
      (p.1 - x 0) ^ 2 + ∑ i, (p.2 i - Fin.tail x i) ^ 2 ≤ s}
    have hT : MeasurableSet T := by
      apply IsClosed.measurableSet
      simp only [T, Set.ofPred_and, Set.ofPred_forall]
      refine (isClosed_Icc.preimage continuous_fst).inter ((isClosed_iInter fun i =>
        isClosed_Icc.preimage ((continuous_apply i).comp continuous_snd)).inter ?_)
      exact isClosed_le (by fun_prop) continuous_const
    have hpre : cut (n + 1) s x = e ⁻¹' T := by
      ext z
      simp [cut, T, e, Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.tail]
      exact and_assoc
    unfold cutVolume
    rw [hpre, hmp.measure_preimage hT.nullMeasurableSet, Measure.prod_apply hT,
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr (fun t => ?_)
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem ht]
      congr 1
      ext w
      simp only [Set.mem_Icc] at ht
      simp [T, cut]
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨ht, h1, by linarith⟩
    · rw [indicator_of_notMem ht]
      have : Prod.mk t ⁻¹' T = ∅ := by
        ext w
        simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h; exact absurd h ht
      rw [this, measure_empty]
