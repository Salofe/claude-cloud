import OMAStatements.S_mo_372602

theorem OMA.solution : type_of% @OMA.S_mo_372602.main := by
  refine ⟨_, _, _, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; simp
  · intro s t p
    simp only [Prod.mk.injEq]
    exact ⟨by ring, trivial⟩
  · intro t
    fun_prop
  · intro t p
    refine ⟨(1, 0), ?_, ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ => p.1 + s) 1 t := (hasDerivAt_id t).const_add p.1
      have h2 : HasDerivAt (fun _ : ℝ => p.2) 0 t := hasDerivAt_const t p.2
      exact h1.prodMk h2
    · intro v
      have : fderiv ℝ (fun q : ℝ × ℝ => q.2) ((p.1 + t, p.2)) = ContinuousLinearMap.snd ℝ ℝ ℝ :=
        (hasFDerivAt_snd).fderiv
      rw [this]
      simp
  · intro p n hn
    have hit : ∀ k : ℕ, ((fun q : ℝ × ℝ => (q.1 + 1, q.2))^[k]) p = (p.1 + k, p.2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        simp only [Prod.mk.injEq]
        push_cast
        exact ⟨by ring, trivial⟩
    intro h
    rw [hit n] at h
    have := congrArg Prod.fst h
    simp at this
    omega
