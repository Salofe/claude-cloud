import OMAStatements.S_mo_452134
import Mathlib

/-! For each `b : Bool` the family "value `b` at every string ending in `1`" is compatible with the
reindexing maps (it depends only on the last vertex), so it gives a cone with point `PUnit`. The two
cones (`b = true`, `b = false`) differ at the constant string `1` in degree `0`, so their lifts into
any limit are different points; hence the limit is not a singleton. -/

namespace OMA.Helpers.MO452134

open CategoryTheory CategoryTheory.Limits OMA.S_mo_452134

def val (b : Bool) : (i : Fin 2) → D i
  | 0 => (PUnit.unit : PUnit)
  | 1 => b

theorem transport (b : Bool) : ∀ (i j : Fin 2) (p : i = j) (y : D i), y = val b i →
    (p ▸ y : D j) = val b j := by
  rintro i j rfl y rfl; rfl

def fam (b : Bool) (n : SimplexCategory) : ProdAt n := fun s => val b (last s)

def s0 : Str (SimplexCategory.mk 0) := OrderHom.const _ 1

end OMA.Helpers.MO452134

open CategoryTheory CategoryTheory.Limits OMA.S_mo_452134 OMA.Helpers.MO452134 in
theorem OMA.solution : type_of% @OMA.S_mo_452134.main := by
  intro X e r h hc c hlim hne
  obtain ⟨eqv⟩ := hne
  let cn : Bool → Cone X := fun b =>
    { pt := PUnit
      π :=
        { app := fun n => TypeCat.ofHom (fun _ => (e n).symm (fam b n))
          naturality := by
            intro m n f
            ext u
            change (e n).symm (fam b n) = X.map f ((e m).symm (fam b m))
            apply (e n).injective
            funext s
            rw [hc f]
            simp only [Equiv.apply_symm_apply]
            exact (transport b _ _ (h f s) _ rfl).symm } }
  have hl : hlim.lift (cn true) PUnit.unit = hlim.lift (cn false) PUnit.unit :=
    eqv.injective (Subsingleton.elim _ _)
  have h0 := congrArg (c.π.app (SimplexCategory.mk 0)) hl
  have ft := types_congr_hom (hlim.fac (cn true) (SimplexCategory.mk 0)) PUnit.unit
  have ff := types_congr_hom (hlim.fac (cn false) (SimplexCategory.mk 0)) PUnit.unit
  simp only [types_comp_apply] at ft ff
  rw [ft, ff] at h0
  have h1 := congrFun (congrArg (e (SimplexCategory.mk 0)) h0) s0
  simp only [cn, TypeCat.ofHom_apply, Equiv.apply_symm_apply, fam] at h1
  exact Bool.noConfusion (show (true : Bool) = false from h1)
