import OMAStatements.S_mo_180689

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180689.main) := by
  intro h
  let A : Matrix (Fin 0) (Fin 1) ℝ := 0
  let b : Fin 0 → ℝ := 0
  have hfeas : OMA.S_mo_180689.feasible A b = Set.univ := by
    ext x
    simp only [OMA.S_mo_180689.feasible, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro i
    exact i.elim0
  obtain ⟨v, hv, -⟩ := h 0 1 A b 0 ⟨0, by rw [hfeas]; trivial, fun y _ => by simp⟩
  rw [hfeas] at hv
  have := hv.2 (x₁ := v - fun _ => 1) (x₂ := v + fun _ => 1) (Set.mem_univ _) (Set.mem_univ _)
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have h1 := congrFun this 0
  simp at h1
