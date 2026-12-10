import OMAStatements.S_mo_70461

theorem OMA.solution : type_of% @OMA.S_mo_70461.main := by
  intro F₁ F₂ _ equiv₁ equiv₂ subst bind eqNum evalGraph hbind hnum htrans hgraph hcomp hrec φ
  let g : ℕ → F₁ := fun k => bind (evalGraph k) φ
  let f : Nat.Partrec.Code → Nat.Partrec.Code :=
    fun c => Nat.Partrec.Code.const (Encodable.encode (g (Encodable.encode c)))
  have hf : Computable f := by
    have h1 : Computable (fun c : Nat.Partrec.Code => g (Encodable.encode c)) :=
      (hcomp φ).comp Computable.encode
    exact Nat.Partrec.Code.primrec_const.to_comp.comp (Computable.encode.comp h1)
  obtain ⟨c, hc⟩ := hrec f hf
  refine ⟨g (Encodable.encode c), ?_⟩
  have hev : Encodable.encode (g (Encodable.encode c)) ∈ c.eval 0 := by
    rw [← hc]
    simp [f, Nat.Partrec.Code.eval_const]
  have h1 := hgraph c _ hev
  exact htrans _ _ _ (hbind _ _ φ h1) (hnum φ _)
