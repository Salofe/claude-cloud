import OMAStatements.S_mo_437816
import Mathlib

open CategoryTheory OMA.S_mo_437816 in
theorem OMA.solution : type_of% @OMA.S_mo_437816.main := by
  rintro ⟨C, cat, a, b, ⟨e⟩⟩
  let A0 : Ana := ⟨PUnit, ⟨PUnit.unit⟩, fun _ => false, fun _ _ => le_rfl⟩
  let A1 : Ana := ⟨PUnit, ⟨PUnit.unit⟩, fun _ => true, fun _ _ => le_rfl⟩
  let f : A0 ⟶ A1 := ⟨PUnit.unit, fun _ _ => Bool.false_le _⟩
  have hobj : e.functor.obj A1 = e.functor.obj A0 :=
    (Discrete.ext (Discrete.eq_of_hom (e.functor.map f))).symm
  let g : A1 ⟶ A0 := e.functor.preimage (eqToHom hobj)
  have := g.component PUnit.unit PUnit.unit
  exact absurd this (by decide)
