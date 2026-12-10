import OMAStatements.S_mo_452134
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace OMA.Helpers

open OMA.S_mo_452134

/-- The labelled point: the unit over vertex 0 and the chosen boolean over vertex 1. -/
def mo452134_pick (b : Bool) : (i : Fin 2) → D i
  | ⟨0, _⟩ => (PUnit.unit : PUnit)
  | ⟨1, _⟩ => b

theorem mo452134_transport (b : Bool) {i j : Fin 2} (h : i = j) :
    h ▸ mo452134_pick b i = mo452134_pick b j := by
  subst h; rfl

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_452134.main := by
  intro X e r h hcompat c hc ⟨eqv⟩
  let x : Bool → (n : SimplexCategory) → X.obj n := fun b n =>
    (e n).symm (fun s => mo452134_pick b (OMA.S_mo_452134.last s))
  have hx : ∀ b {m n : SimplexCategory} (f : m ⟶ n), X.map f (x b m) = x b n := by
    intro b m n f
    apply (e n).injective
    funext s
    rw [hcompat]
    simp only [x, Equiv.apply_symm_apply]
    exact mo452134_transport b (h f s)
  let cone : Bool → Cone X := fun b =>
    { pt := PUnit
      π := { app := fun n => TypeCat.ofHom (fun _ => x b n)
             naturality := by
               intro m n f
               apply ConcreteCategory.hom_ext
               intro u
               simp only [Functor.const_obj_obj, Functor.const_obj_map, types_comp_apply,
                 types_id_apply]
               exact (hx b f).symm } }
  have hfac : ∀ b (n : SimplexCategory), c.π.app n (hc.lift (cone b) PUnit.unit) = x b n := by
    intro b n
    have := types_congr_hom (hc.fac (cone b) n) PUnit.unit
    simp only [types_comp_apply] at this
    exact this
  have hsame : hc.lift (cone true) PUnit.unit = hc.lift (cone false) PUnit.unit :=
    eqv.injective (Subsingleton.elim _ _)
  have h0 : x true (SimplexCategory.mk 0) = x false (SimplexCategory.mk 0) := by
    rw [← hfac, ← hfac, hsame]
  have h1 := congrArg (fun y => e (SimplexCategory.mk 0) y (OrderHom.const _ 1)) h0
  simp only [x, Equiv.apply_symm_apply] at h1
  have h2 : true = false := h1
  exact absurd h2 (by decide)
