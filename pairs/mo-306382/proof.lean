import OMAStatements.S_mo_306382

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_306382.main := by
  intro v hv _ U hU _ hchar _
  refine ⟨?_, U, hU, ‹_›, le_rfl, ?_⟩
  · set A := (fderiv ℝ v 0).toLinearMap
    have hA2 : A ^ 2 = 0 := by
      have h := LinearMap.aeval_self_charpoly A
      rw [hchar] at h
      simpa using h
    have h2 : ((2 : ℕ) : ℕ∞) = 2 := rfl
    rw [eq_top_iff]
    intro x _
    rw [← h2, Module.End.mem_genEigenspace_nat]
    simp [hA2]
  · intro x hx
    obtain ⟨α, hα0, ε, hε, hα⟩ :=
      (hv.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
    refine ⟨α, hα0, ?_⟩
    have hIoo : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Set.Ioo (0 - ε) (0 + ε) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hcont : ContinuousAt α 0 := (hα 0 (by constructor <;> linarith)).continuousAt
    have hU' : ∀ᶠ t in 𝓝 (0 : ℝ), α t ∈ U := by
      apply hcont.preimage_mem_nhds
      rw [hα0]
      exact hU.mem_nhds hx
    filter_upwards [hIoo, hU'] with t ht htU
    exact ⟨htU, hα t ht⟩
