import OMAStatements.S_mo_44704

theorem OMA.solution : type_of% @OMA.S_mo_44704.main := by
  rintro ⟨n, g, oa, pos, hrel, huniv⟩
  have hstep : ∀ i : Fin n, g i.castSucc = g i.succ := by
    intro i
    have := hrel.1 i
    split_ifs at this
    · exact this
    · exact this
  have hconst : ∀ k : ℕ, ∀ hk : k < n + 1, g ⟨k, hk⟩ = g 0 := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have := hstep ⟨k, by omega⟩
      rw [← ih (by omega)]
      exact this.symm
  obtain ⟨f, _, huniq⟩ := huniv Bool g hrel
  have h1 := huniq id ⟨fun x y => rfl, fun i => rfl⟩
  have h2 := huniq (fun _ => g 0) ⟨fun x y => rfl, fun i => (hconst i.1 i.2).symm⟩
  have e : (id : Bool → Bool) = fun _ => g 0 := h1.trans h2.symm
  have ht := congrFun e true
  have hf := congrFun e false
  simp only [id] at ht hf
  rw [← hf] at ht
  exact Bool.noConfusion ht
