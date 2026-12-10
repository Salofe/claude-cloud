import OMAStatements.S_mo_455279

open Filter Topology OMA.S_mo_455279

theorem OMA.solution : type_of% @OMA.S_mo_455279.main := by
  intro K V H _ _ _ _ _ J φ E u hE hJ hu huE hdense
  have hJb : ∀ x, ‖J x‖ ≤ Real.sqrt E⁻¹ * ‖x‖ := by
    intro x
    have h1 : ‖J x‖ ^ 2 ≤ E⁻¹ * ‖x‖ ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ hE, mul_comm]; exact hJ x
    calc ‖J x‖ = Real.sqrt (‖J x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (E⁻¹ * ‖x‖ ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt E⁻¹ * ‖x‖ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  let Jc : V →L[K] H := J.mkContinuous _ hJb
  have hJc : ∀ x, Jc x = J x := fun x => rfl
  have hJu : 0 < ‖J u‖ ^ 2 := by have := norm_pos_iff.2 hu; positivity
  have hRu : ‖u‖ ^ 2 / ‖J u‖ ^ 2 = E := by rw [huE, mul_div_assoc, div_self hJu.ne', mul_one]
  have hcont : ContinuousAt (fun x => ‖x‖ ^ 2 / ‖Jc x‖ ^ 2) u :=
    ((continuous_norm.pow 2).continuousAt).div
      (((continuous_norm.comp Jc.continuous).pow 2).continuousAt) (by simpa [hJc] using hJu.ne')
  have hcontJ : ContinuousAt (fun x => ‖Jc x‖ ^ 2) u :=
    ((continuous_norm.comp Jc.continuous).pow 2).continuousAt
  have hlow : ∀ (x : V), J x ≠ 0 → E ≤ ‖x‖ ^ 2 / ‖J x‖ ^ 2 := by
    intro x hx
    have : 0 < ‖J x‖ ^ 2 := by have := norm_pos_iff.2 hx; positivity
    rw [le_div_iff₀ this]; exact hJ x
  have hmono : ∀ n m, n ≤ m → trial (K := K) φ n ≤ trial (K := K) φ m := by
    intro n m h
    exact Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.2 h))
  have key : ∀ a, E < a → ∃ n, ∃ x ∈ trial (K := K) φ n, J x ≠ 0 ∧ ‖x‖ ^ 2 / ‖J x‖ ^ 2 < a := by
    intro a ha
    have h1 : ∀ᶠ x in 𝓝 u, ‖x‖ ^ 2 / ‖Jc x‖ ^ 2 < a := by
      apply hcont.eventually (gt_mem_nhds _)
      simpa [hJc, hRu] using ha
    have h2 : ∀ᶠ x in 𝓝 u, 0 < ‖Jc x‖ ^ 2 :=
      hcontJ.eventually (lt_mem_nhds (by simpa [hJc] using hJu))
    obtain ⟨U, hUsub, hUo, huU⟩ := mem_nhds_iff.1 (h1.and h2)
    obtain ⟨x, hxU, hxS⟩ := hdense.inter_open_nonempty U hUo ⟨u, huU⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hxS
    obtain ⟨hx1, hx2⟩ := hUsub hxU
    refine ⟨n, x, hn, ?_, by simpa [hJc] using hx1⟩
    intro h0
    simp [hJc, h0] at hx2
  rw [tendsto_order]
  constructor
  · intro a' ha'
    obtain ⟨n, x, hx, hJx, -⟩ := key (E + 1) (by linarith)
    filter_upwards [eventually_ge_atTop n] with m hm
    have hne : Set.Nonempty {r : ℝ | ∃ x ∈ trial (K := K) φ m, J x ≠ 0 ∧ r = ‖x‖ ^ 2 / ‖J x‖ ^ 2} :=
      ⟨_, x, hmono n m hm hx, hJx, rfl⟩
    have : E ≤ sInf {r : ℝ | ∃ x ∈ trial (K := K) φ m, J x ≠ 0 ∧ r = ‖x‖ ^ 2 / ‖J x‖ ^ 2} := by
      apply le_csInf hne
      rintro r ⟨y, -, hy, rfl⟩
      exact hlow y hy
    linarith
  · intro a' ha'
    obtain ⟨n, x, hx, hJx, hlt⟩ := key a' ha'
    filter_upwards [eventually_ge_atTop n] with m hm
    have hbdd : BddBelow {r : ℝ | ∃ x ∈ trial (K := K) φ m, J x ≠ 0 ∧ r = ‖x‖ ^ 2 / ‖J x‖ ^ 2} := by
      refine ⟨E, ?_⟩
      rintro r ⟨y, -, hy, rfl⟩
      exact hlow y hy
    exact lt_of_le_of_lt (csInf_le hbdd ⟨x, hmono n m hm hx, hJx, rfl⟩) hlt
