import OMAStatements.S_mo_36576

namespace OMA.Helpers
open CategoryTheory Simplicial Opposite

theorem scov36576_comp (Z : SSet) {a b : SimplexCategory} (f : a ⟶ b) (w : Z.obj (op b)) :
    Z.map (SimplexCategory.const ⦋0⦌ b (f.toOrderHom 0)).op w =
      Z.map (SimplexCategory.const ⦋0⦌ a 0).op (Z.map f.op w) := by
  rw [← SimplexCategory.const_comp, op_comp, Functor.map_comp_apply]

end OMA.Helpers

open CategoryTheory Simplicial Opposite OMA.S_mo_36576 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_36576.main := by
  intro X Y p
  constructor
  · intro h b y i
    exact h _ y
  · intro h a b f y
    constructor
    · intro x1 x2 h12
      have hv : X.map f.op x1.val = X.map f.op x2.val := congrArg Subtype.val h12
      apply (h b y (f.toOrderHom 0)).1
      apply Subtype.ext
      show X.map (SimplexCategory.const ⦋0⦌ b (f.toOrderHom 0)).op x1.val =
        X.map (SimplexCategory.const ⦋0⦌ b (f.toOrderHom 0)).op x2.val
      rw [scov36576_comp X f, scov36576_comp X f, hv]
    · intro z
      have hz0 : p.app _ (X.map (SimplexCategory.const ⦋0⦌ a 0).op z.val) =
          Y.map (SimplexCategory.const ⦋0⦌ b (f.toOrderHom 0)).op y := by
        rw [scov36576_comp Y f]
        exact (p.naturality_apply _ _).trans (congrArg _ z.property)
      obtain ⟨x, hx⟩ := (h b y (f.toOrderHom 0)).2 ⟨_, hz0⟩
      refine ⟨x, ?_⟩
      have hxv : X.map (SimplexCategory.const ⦋0⦌ b (f.toOrderHom 0)).op x.val =
          X.map (SimplexCategory.const ⦋0⦌ a 0).op z.val := congrArg Subtype.val hx
      apply (h a (Y.map f.op y) 0).1
      apply Subtype.ext
      show X.map (SimplexCategory.const ⦋0⦌ a 0).op (X.map f.op x.val) =
        X.map (SimplexCategory.const ⦋0⦌ a 0).op z.val
      rw [← scov36576_comp X f, hxv]
