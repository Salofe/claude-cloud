import OMAStatements.S_mo_381633
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_mo_381633 in
theorem OMA.solution : type_of% @OMA.S_mo_381633.main := by
  classical
  intro Ω ι mΩ μ _ m h_le
  have part1 : ∀ (k : ℕ) (G : SimpleGraph ι), (∀ i, (G.neighborSet i).encard ≤ k) →
      iIndep m μ → GraphDependent m μ k G := by
    intro k G hdeg hind
    refine ⟨hdeg, fun i => ?_⟩
    have hdis : Disjoint ({i} : Set ι) {j | j ≠ i ∧ ¬ G.Adj i j} := by
      rw [Set.disjoint_singleton_left]
      intro h
      exact h.1 rfl
    have := indep_iSup_of_disjoint h_le hind hdis
    simpa using this
  refine ⟨part1, ⟨?_, fun h => ⟨⊥, part1 0 ⊥ (by simp) h⟩⟩⟩
  rintro ⟨G, hdeg, hind⟩
  have hnadj : ∀ i j, ¬ G.Adj i j := by
    intro i j hij
    have h0 : (G.neighborSet i).encard = 0 := by
      have := hdeg i
      simpa using this
    rw [Set.encard_eq_zero] at h0
    have : j ∈ G.neighborSet i := hij
    rw [h0] at this
    exact this
  refine (iIndep_iff _ _).2 fun s => ?_
  induction s using Finset.induction_on with
  | empty => intro f _; simp
  | insert a s ha ih =>
    intro f hf
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    have hA : MeasurableSet[m a] (f a) := hf a (Finset.mem_insert_self a s)
    have hB : MeasurableSet[⨆ j ∈ {j | j ≠ a ∧ ¬ G.Adj a j}, m j] (⋂ i ∈ s, f i) := by
      refine Finset.measurableSet_biInter s fun i hi => ?_
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      exact (le_iSup₂ (f := fun j (_ : j ∈ {j | j ≠ a ∧ ¬ G.Adj a j}) => m j) i
        ⟨hne, hnadj a i⟩) _ (hf i (Finset.mem_insert_of_mem hi))
    rw [(Indep_iff _ _ μ).1 (hind a) _ _ hA hB,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
