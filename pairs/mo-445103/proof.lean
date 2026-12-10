import OMAStatements.S_mo_445103

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_445103.main := by
  intro X _ P _ _ r g hg e
  have hT : Tendsto g cofinite (𝓝 e) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro s
    apply tendsto_const_nhds.congr'
    have : ∀ᶠ x in cofinite, x ∉ s := s.finite_toSet.eventually_cofinite_notMem
    filter_upwards [this] with x hx
    exact (hg x s hx).symm
  refine ⟨hT, fun H _ _ _ h hh ⟨φ, hφ, hφe, hφg⟩ => hh ?_⟩
  have h2 : Tendsto (fun x => φ (g x)) cofinite (𝓝 (φ e)) := (hφ.tendsto e).comp hT
  rw [hφe, nhds_discrete, tendsto_pure] at h2
  obtain ⟨x, hx⟩ := h2.exists
  rw [hφg] at hx
  exact hx
