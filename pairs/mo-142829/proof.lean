import OMAStatements.S_mo_142829

open OMA.S_mo_142829

theorem OMA.solution : type_of% @OMA.S_mo_142829.main := by
  intro n hn b
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    funext v
    rcases v with ⟨s', t⟩ | ⟨i, t⟩
    · cases s' <;> rcases hs with rfl | rfl <;> simp [A, u] <;> norm_num
    · cases b <;> simp [A, u]
  · intro r x hr hx0 hx
    have hr0 : r ≠ 0 := by intro h; rw [h] at hr; norm_num at hr
    have hr2 : r * r ≠ 1 := by
      intro h
      have : |r| * |r| = 1 := by rw [← abs_mul, h, abs_one]
      nlinarith [abs_nonneg r]
    have e : ∀ v, A n b x v = r * x v := fun v => by
      have := congrFun hx v; simpa using this
    have hinr : ∀ i t, x (.inr (i, t)) = 0 := by
      intro i t
      have h1 := e (.inr (i, t))
      have h2 := e (.inr (i, !t))
      cases b
      · simp [A] at h1
        rcases h1 with h | h
        · exact absurd h hr0
        · exact h
      · simp [A] at h1 h2
        have : (r * r - 1) * x (.inr (i, t)) = 0 := by
          rw [h1] at h2; linear_combination -h2
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (by linarith) hr2
        · exact h
    have a1 := e (.inl (false, false))
    have a2 := e (.inl (false, true))
    have a3 := e (.inl (true, false))
    have a4 := e (.inl (true, true))
    simp only [A, Bool.not_false, Bool.not_true] at a1 a2 a3 a4
    have hp : x (.inl (false, false)) = x (.inl (false, true)) :=
      mul_left_cancel₀ hr0 (by rw [← a1, ← a2])
    have hq : x (.inl (true, false)) = x (.inl (true, true)) :=
      mul_left_cancel₀ hr0 (by rw [← a3, ← a4])
    rw [← hp] at a3 a4
    rw [← hq] at a1 a2
    have hne : x (.inl (false, false)) ≠ 0 := by
      intro h0
      apply hx0
      have hq0 : x (.inl (true, false)) = 0 := by
        have : r * x (.inl (true, false)) = 0 := by rw [← a3, h0]; ring
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hr0
        · exact h
      funext v
      rcases v with ⟨s', t⟩ | ⟨i, t⟩
      · cases s' <;> cases t <;> simp only [Pi.zero_apply]
        · exact h0
        · rw [← hp]; exact h0
        · exact hq0
        · rw [← hq]; exact hq0
      · exact hinr i t
    have hsq : r * r = 4 := by
      have h5 : (r * r - 4) * x (.inl (false, false)) = 0 := by
        linear_combination -r * a1 - 2 * a3
      rcases mul_eq_zero.1 h5 with h | h
      · linarith
      · exact absurd h hne
    refine ⟨r / 2, ?_, by ring, x (.inl (false, false)), ?_⟩
    · have : (r - 2) * (r + 2) = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    · have hqv : x (.inl (true, false)) = r / 2 * x (.inl (false, false)) := by
        linarith
      funext v
      rcases v with ⟨s', t⟩ | ⟨i, t⟩
      · cases s' <;> cases t <;> simp only [Pi.smul_apply, smul_eq_mul, u, mul_one]
        · rw [← hp]
        · rw [hqv]; ring
        · rw [← hq, hqv]; ring
      · simp [u, hinr i t]
  · let v0 : V n := .inr (⟨0, hn⟩, false)
    let v1 : V n := .inr (⟨0, hn⟩, true)
    refine ⟨Pi.single v0 1, ?_, ?_⟩
    · rw [Finset.sum_eq_single v0]
      · simp
      · intro w _ hw; simp [Pi.single_apply, hw]
      · simp
    · have hle := Finset.single_le_sum (f := fun v => (A n b (Pi.single v0 1) v -
          (A n false (Pi.single v0 1) v + A n true (Pi.single v0 1) v) / 2) ^ 2)
        (fun v _ => sq_nonneg _) (Finset.mem_univ v1)
      refine le_trans ?_ hle
      cases b <;> simp [A, v0, v1] <;> norm_num
