import OMAStatements.S_mo_356092

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_356092.main := by
  intro ι s w hw hpos
  classical
  refine ⟨fun f B hB => ?_, fun ⟨a, ha, b, hb, hab, hwa, hwb⟩ K hK => ?_⟩
  · unfold OMA.S_mo_356092.momentRatio at hB
    rw [div_le_iff₀ hpos] at hB
    by_contra hcon
    push Not at hcon
    have hlt : ∀ i ∈ s, 0 < w i → B < f i := by
      intro i hi hwi
      by_contra hle
      push Not at hle
      have := hcon i hi hwi hle
      obtain ⟨hnn, habs⟩ := this
      rw [abs_of_nonneg (hnn i hi)] at habs
      linarith
    obtain ⟨i, hi, hwi⟩ : ∃ i ∈ s, 0 < w i := by
      by_contra hno
      push Not at hno
      have : ∑ i ∈ s, w i ≤ 0 := sum_nonpos hno
      linarith
    have hstrict : ∑ i ∈ s, w i * B < ∑ i ∈ s, w i * f i := by
      apply sum_lt_sum
      · intro j hj
        rcases (hw j hj).lt_or_eq with h | h
        · exact mul_le_mul_of_nonneg_left (hlt j hj h).le h.le
        · rw [← h]; simp
      · exact ⟨i, hi, mul_lt_mul_of_pos_left (hlt i hi hwi) hwi⟩
    rw [← sum_mul] at hstrict
    linarith
  · set S' := ∑ i ∈ s.erase b, w i with hS'
    have hS'pos : 0 < S' := by
      have : w a ≤ S' := single_le_sum (fun j hj => hw j (mem_of_mem_erase hj))
        (mem_erase.mpr ⟨hab, ha⟩)
      linarith
    set M := (K + 1) * (1 + w b / S') with hM
    have hMK : K < M := by
      have : 0 < w b / S' := div_pos hwb hS'pos
      nlinarith
    let f : ι → ℝ := fun i => if i = b then -(M * S' / w b) else M
    refine ⟨f, ?_, fun i hi => ?_⟩
    · unfold OMA.S_mo_356092.momentRatio
      rw [← add_sum_erase s _ hb]
      have h1 : ∑ x ∈ s.erase b, w x * f x = M * S' := by
        rw [hS', mul_sum]
        apply sum_congr rfl
        intro j hj
        simp only [f, if_neg (ne_of_mem_erase hj)]
        ring
      rw [h1]
      simp only [f, if_true]
      field_simp
      ring
    · simp only [f]
      split_ifs with hib
      · rw [abs_neg, abs_of_pos (by positivity)]
        rw [hM]
        have e : (K + 1) * (1 + w b / S') * S' / w b = (K + 1) * (S' / w b + 1) := by
          field_simp
        rw [e]
        have : 0 < S' / w b := div_pos hS'pos hwb
        nlinarith
      · rw [abs_of_pos (by linarith)]
        exact hMK
