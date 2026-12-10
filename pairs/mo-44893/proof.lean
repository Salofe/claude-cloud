import OMAStatements.S_mo_44893

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_44893.main := by
  intro h
  let c := Types.binaryCoproductCocone (PUnit : Type) (PUnit : Type)
  have hc : IsColimit c := Types.binaryCoproductColimit PUnit PUnit
  have hy : IsColimit (yoneda.mapCocone c) := isColimitOfPreserves yoneda hc
  let P : Typeᵒᵖ ⥤ Type := (Functor.const Typeᵒᵖ).obj Bool
  let s : Cocone (pair (PUnit : Type) (PUnit : Type) ⋙ yoneda) :=
    { pt := P
      ι := Discrete.natTrans (fun j =>
        { app := fun _ => TypeCat.ofHom (fun _ => decide (j.as = WalkingPair.left))
          naturality := by intros; rfl }) }
  let d := hy.desc s
  let z : (PEmpty : Type) ⟶ (PUnit ⊕ PUnit : Type) := TypeCat.ofHom (fun e => PEmpty.elim e)
  let r : (PEmpty : Type) ⟶ (PUnit : Type) := TypeCat.ofHom (fun e => PEmpty.elim e)
  have key : ∀ (b : Bool) (g : (PUnit : Type) ⟶ (PUnit ⊕ PUnit : Type)),
      d.app (Opposite.op PUnit) g = b → d.app (Opposite.op PEmpty) z = b := by
    intro b g hg
    have hn := congrArg (fun t => t g) (d.naturality r.op)
    have e1 : r ≫ g = z := by
      ext e
      exact PEmpty.elim e
    rw [← hg]
    calc d.app (Opposite.op PEmpty) z
        = d.app (Opposite.op PEmpty) ((yoneda.mapCocone c).pt.map r.op g) := by
          rw [← e1]
          rfl
      _ = d.app (Opposite.op PUnit) g := hn
  have hL : d.app (Opposite.op PUnit) (c.ι.app ⟨WalkingPair.left⟩) = true := by
    have := congrArg (fun t => t.app (Opposite.op (PUnit : Type)) (𝟙 (PUnit : Type)))
      (hy.fac s ⟨WalkingPair.left⟩)
    exact this
  have hR : d.app (Opposite.op PUnit) (c.ι.app ⟨WalkingPair.right⟩) = false := by
    have := congrArg (fun t => t.app (Opposite.op (PUnit : Type)) (𝟙 (PUnit : Type)))
      (hy.fac s ⟨WalkingPair.right⟩)
    exact this
  have h1 := key true _ hL
  have h2 := key false _ hR
  rw [h1] at h2
  exact Bool.noConfusion h2
