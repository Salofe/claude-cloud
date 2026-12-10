import OMAStatements.S_mo_47417

theorem OMA.solution : type_of% @OMA.S_mo_47417.main := by
  refine ⟨fun t p => (p.1 + p.2 * t, p.2), fun t p => (p.1 * Real.exp (p.2 * t), p.2),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · intro z; simp
  · intro t u z; ext <;> simp; ring
  · intro z; simp
  · intro t u z
    ext <;> simp only
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  · intro t x s; exact ⟨rfl, rfl⟩
  · refine ⟨fun _ => 0, contDiff_const, fun t x => ?_⟩
    simp
  · intro δ hδ
    refine ⟨δ / 2, ?_, ?_, ?_⟩
    · rw [abs_of_pos (by positivity)]; linarith
    · positivity
    · rintro ⟨Ψ, hΨ⟩
      have h := congrArg Prod.fst (hΨ 1 0)
      simp at h
      linarith
