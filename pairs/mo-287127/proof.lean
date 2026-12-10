import OMAStatements.S_mo_287127

open OMA.S_mo_287127 in
theorem OMA.solution : type_of% @OMA.S_mo_287127.main := by
  intro hT2
  classical
  let mk : (ℂ ⊕ OnePoint ℂ) → GluedLine := Quot.mk _
  let f : (ℂ ⊕ OnePoint ℂ) → ℕ := fun s => match s with
    | Sum.inl z => if ‖z‖ < 1 then 0 else 1
    | Sum.inr w => if ∃ z : ℂ, ‖z‖ < 1 ∧ w = (z : OnePoint ℂ) then 0 else 2
  have hf : ∀ a b, DiskIdentification a b → f a = f b := by
    intro a b h
    cases h with
    | identify z hz =>
      simp only [f, if_pos hz]
      rw [if_pos ⟨z, hz, rfl⟩]
  have hne : mk (Sum.inl 1) ≠ mk (Sum.inr ((1 : ℂ) : OnePoint ℂ)) := by
    intro h
    have := congrArg (Quot.lift f hf) h
    simp only [mk, f] at this
    rw [if_neg (by simp), if_neg] at this
    · omega
    · rintro ⟨z, hz, hz1⟩
      have : z = 1 := (OnePoint.coe_injective hz1).symm
      rw [this] at hz
      simp at hz
  obtain ⟨U, V, hU, hV, h1U, h1V, hUV⟩ := t2_separation hne
  have hcU : Continuous (fun z : ℂ => mk (Sum.inl z)) :=
    continuous_quot_mk.comp continuous_inl
  have hcV : Continuous (fun z : ℂ => mk (Sum.inr (z : OnePoint ℂ))) :=
    continuous_quot_mk.comp (continuous_inr.comp OnePoint.continuous_coe)
  have hW : IsOpen ((fun z : ℂ => mk (Sum.inl z)) ⁻¹' U ∩
      (fun z : ℂ => mk (Sum.inr (z : OnePoint ℂ))) ⁻¹' V) :=
    (hU.preimage hcU).inter (hV.preimage hcV)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW 1 ⟨h1U, h1V⟩
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  let z : ℂ := ((1 - δ / 2 : ℝ) : ℂ)
  have hz : ‖z‖ < 1 := by
    simp only [z, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]
    linarith
  have hzb : z ∈ Metric.ball (1 : ℂ) ε := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have : z - 1 = ((-(δ / 2) : ℝ) : ℂ) := by
      simp only [z]
      push_cast
      ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hzU, hzV⟩ := hball hzb
  have heq : mk (Sum.inl z) = mk (Sum.inr (z : OnePoint ℂ)) :=
    Quot.sound (DiskIdentification.identify z hz)
  simp only [Set.mem_preimage] at hzU hzV
  rw [heq] at hzU
  exact Set.disjoint_left.mp hUV hzU hzV
