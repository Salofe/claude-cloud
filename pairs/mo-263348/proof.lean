import OMAStatements.S_mo_263348

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_263348.main := by
  intro C D _ _ A F X e
  refine ⟨e.hom ≫ yonedaMap A X, fun G => ⟨?_, ?_⟩⟩
  · intro φ ψ h
    apply yonedaEquiv.injective
    have := congrArg (fun θ : F ⟶ A.op ⋙ G => θ.app (op X) (e.inv.app (op X) (𝟙 X))) h
    simpa [yonedaEquiv_apply, yonedaMap] using this
  · intro ψ
    refine ⟨yonedaEquiv.symm (ψ.app (op X) (e.inv.app (op X) (𝟙 X))), ?_⟩
    ext Y x
    have hx : x = F.map (e.hom.app Y x).op (e.inv.app (op X) (𝟙 X)) := by
      have h1 := NatTrans.naturality_apply e.inv (e.hom.app Y x).op (𝟙 X)
      simp at h1
      exact h1
    have key : ψ.app Y x = G.map (A.map (e.hom.app Y x)).op (ψ.app (op X) (e.inv.app (op X) (𝟙 X))) := by
      have h2 := NatTrans.naturality_apply ψ (e.hom.app Y x).op (e.inv.app (op X) (𝟙 X))
      rw [← hx] at h2
      simpa using h2
    refine Eq.trans ?_ key.symm
    simp [yonedaMap, yonedaEquiv_symm_app_apply]
