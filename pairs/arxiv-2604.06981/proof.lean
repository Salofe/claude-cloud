import OMAStatements.S_arxiv_2604_06981
import Mathlib

open Filter Topology OMA.S_arxiv_2604_06981 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_06981.main := by
  intro n ε hε
  have hpos : ∀ y : Exterior n ε, 0 < ‖y.val‖ := fun y => lt_of_lt_of_le hε y.2
  have hcoord : ∀ (x : Space n) (i : Fin n), |x i| ≤ ‖x‖ := by
    intro x i
    have := PiLp.norm_apply_le x i
    simpa [Real.norm_eq_abs] using this
  refine ⟨fun i => ⟨?_, ?_⟩, fun x y hxy => ?_, fun x => ?_⟩
  · unfold generator
    refine Continuous.div ?_ ?_ (fun y => (pow_pos (hpos y) 2).ne')
    · exact (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    · exact (continuous_norm.comp continuous_subtype_val).pow 2
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    rw [Filter.Eventually, mem_cocompact]
    refine ⟨{y : Exterior n ε | ‖y.val‖ ≤ 1 / δ}, ?_, ?_⟩
    · rw [Subtype.isCompact_iff]
      have hsub : Subtype.val '' {y : Exterior n ε | ‖y.val‖ ≤ 1 / δ} =
          Metric.closedBall (0 : Space n) (1 / δ) ∩ {y | ε ≤ ‖y‖} := by
        ext z
        simp only [Set.mem_image, Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right,
          Set.mem_inter_iff]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨z, h2⟩, h1, rfl⟩
      rw [hsub]
      exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
    · intro y hy
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hy
      simp only [Set.mem_setOf_eq, dist_zero_right, Real.norm_eq_abs, generator]
      have hy0 := hpos y
      rw [abs_div, abs_of_pos (pow_pos hy0 2), div_lt_iff₀ (pow_pos hy0 2)]
      have h1 := hcoord y.val i
      have h2 : 1 < δ * ‖y.val‖ := by
        rw [div_lt_iff₀ hδ] at hy
        linarith
      nlinarith
  · by_contra hall
    push Not at hall
    have hv : (‖x.val‖ ^ 2)⁻¹ • x.val = (‖y.val‖ ^ 2)⁻¹ • y.val := by
      ext i
      have := hall i
      simp only [generator] at this
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [inv_mul_eq_div, inv_mul_eq_div]
      exact this
    have hx0 := hpos x
    have hy0 := hpos y
    have hn := congrArg norm hv
    rw [norm_smul, norm_smul, norm_inv, norm_inv, norm_pow, norm_pow, norm_norm, norm_norm] at hn
    have hxy' : ‖x.val‖ = ‖y.val‖ := by
      field_simp at hn
      nlinarith [hn]
    rw [hxy'] at hv
    have hne : (‖y.val‖ ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_pos hy0 2).ne'
    exact hxy (Subtype.ext (smul_right_injective _ hne hv))
  · have hx0 := hpos x
    by_contra hall
    push Not at hall
    apply hx0.ne'
    rw [norm_eq_zero]
    ext i
    have := hall i
    simp only [generator] at this
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · simpa using h
    · exact absurd h (pow_pos hx0 2).ne'
