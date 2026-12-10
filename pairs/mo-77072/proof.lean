import OMAStatements.S_mo_77072

open Set Metric Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_77072.main := by
  intro p _ n hn E Z ⟨f, hf, himg⟩
  have hZc : IsCompact Z := isCompact_closedBall 0 1
  have hc : IsCompact (Z \ {0}) := himg ▸ hZc.image_of_continuousOn hf
  have hcl : IsClosed (Z \ {0}) := hc.isClosed
  let x : ℕ → E := fun k _ => (p : ℚ_[p]) ^ (k + 1)
  have hpn : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hx : Tendsto x atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hpn
    exact this.comp (tendsto_add_atTop_nat 1)
  have hmem : ∀ k, x k ∈ Z \ {0} := by
    intro k
    refine ⟨?_, ?_⟩
    · show x k ∈ closedBall (0 : E) 1
      rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      simp only [x, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hpn.le
    · intro h
      have h0 := congrFun (mem_singleton_iff.mp h) ⟨0, by omega⟩
      simp only [x] at h0
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h0
  have := hcl.mem_of_tendsto hx (Eventually.of_forall hmem)
  exact this.2 rfl
