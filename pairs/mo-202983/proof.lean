import OMAStatements.S_mo_202983

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_202983.main := by
  intro F X a b U hU hloc hab ⟨M, ⟨e⟩⟩
  apply hab
  have hmap : e.hom.app (op X) a = e.hom.app (op X) b := by
    apply ConcreteCategory.hom_ext
    intro x
    let i : TopCat.of (U x) ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    have na := congrFun (congrArg (fun t => (ConcreteCategory.hom t : _ → _)) (e.hom.naturality i.op)) a
    have nb := congrFun (congrArg (fun t => (ConcreteCategory.hom t : _ → _)) (e.hom.naturality i.op)) b
    simp only [types_comp, Function.comp_apply] at na nb
    have h := hloc x
    have hcomp : i ≫ e.hom.app (op X) a = i ≫ e.hom.app (op X) b := by
      have h1 : (yoneda.obj M).map i.op (e.hom.app (op X) a) = i ≫ e.hom.app (op X) a := rfl
      have h2 : (yoneda.obj M).map i.op (e.hom.app (op X) b) = i ≫ e.hom.app (op X) b := rfl
      rw [← h1, ← h2, ← na, ← nb]
      exact congrArg _ h
    have := congrArg (fun g => (ConcreteCategory.hom g : _ → _) ⟨x, hU x⟩) hcomp
    simpa [i] using this
  have := congrArg (fun t => e.inv.app (op X) t) hmap
  simpa using this
