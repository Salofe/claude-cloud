import OMAStatements.S_mo_354580

theorem OMA.solution : type_of% @OMA.S_mo_354580.main := by
  intro V _ _ σ hσ v
  have hss : ∀ w, σ (σ w) = w := fun w => by
    have := LinearMap.congr_fun hσ w
    simpa using this
  refine ⟨((1 / 2 : ℂ) • (v + σ v), (1 / 2 : ℂ) • (v - σ v)), ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [map_smul, map_add, hss]
    rw [add_comm]
  · simp only [map_smul, map_sub, hss, ← smul_neg, neg_sub]
  · rw [← smul_add]
    have : v + σ v + (v - σ v) = (2 : ℂ) • v := by
      rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  · rintro ⟨a, b⟩ ⟨ha, hb, hv⟩
    simp only at ha hb hv
    have hsv : σ v = a - b := by rw [hv, map_add, ha, hb, sub_eq_add_neg]
    rw [hsv, hv]
    have e1 : a + b + (a - b) = (2 : ℂ) • a := by rw [two_smul]; abel
    have e2 : a + b - (a - b) = (2 : ℂ) • b := by rw [two_smul]; abel
    rw [e1, e2, smul_smul, smul_smul]
    norm_num
