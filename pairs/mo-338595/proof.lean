import OMAStatements.S_mo_338595
import Mathlib

namespace OMA.Helpers

open CategoryTheory OMA.S_mo_338595

universe u v w t

/-- Parametrisation of the fibre over `y` by `G`, along a fixed path `c : o ⟶ y`. -/
noncomputable def m338φ {X : Type u} [Groupoid.{v} X] {G : Type w} [Group G]
    (T : Transport.{u,v,w,t} X G) {o y : X} (p0 : T.F o) (c : o ⟶ y) : G ≃ T.F y :=
  (Equiv.ofBijective (T.act p0) (T.principal p0)).trans (T.move c)

theorem m338φ_apply {X : Type u} [Groupoid.{v} X] {G : Type w} [Group G]
    (T : Transport.{u,v,w,t} X G) {o y : X} (p0 : T.F o) (c : o ⟶ y) (k : G) :
    m338φ T p0 c k = T.move c (T.act p0 k) := rfl

theorem m338φ_mul {X : Type u} [Groupoid.{v} X] {G : Type w} [Group G]
    (T : Transport.{u,v,w,t} X G) {o y : X} (p0 : T.F o) (c : o ⟶ y) (k g : G) :
    m338φ T p0 c (k * g) = T.act (m338φ T p0 c k) g := by
  rw [m338φ_apply, m338φ_apply, ← T.assoc, T.equivariant]

/-- Transport along `a` in the `G`-coordinates, via the loop `c x ≫ a ≫ inv (c y)`. -/
theorem m338_move {X : Type u} [Groupoid.{v} X] {G : Type w} [Group G]
    (T : Transport.{u,v,w,t} X G) {o x y : X} (p0 : T.F o) (cx : o ⟶ x) (cy : o ⟶ y)
    (a : x ⟶ y) (h k : G) (hh : T.move (cx ≫ a ≫ Groupoid.inv cy) p0 = T.act p0 h) :
    T.move a (m338φ T p0 cx k) = m338φ T p0 cy (h * k) := by
  have hl : cx ≫ a = (cx ≫ a ≫ Groupoid.inv cy) ≫ cy := by
    simp [Category.assoc]
  rw [m338φ_apply, m338φ_apply, ← T.comp, hl, T.comp, T.equivariant, hh, T.assoc]

end OMA.Helpers

open CategoryTheory OMA.Helpers OMA.S_mo_338595 in
theorem OMA.solution : type_of% @OMA.S_mo_338595.main := by
  classical
  intro X _ G _ P Q o conn p q hol
  let c : ∀ y, o ⟶ y := fun y => (conn y).some
  let e : ∀ y, P.F y ≃ Q.F y := fun y => (m338φ P p (c y)).symm.trans (m338φ Q q (c y))
  have he : ∀ y k, e y (m338φ P p (c y) k) = m338φ Q q (c y) k := by
    intro y k
    simp [e]
  have hloop : ∀ (l : o ⟶ o), ∃ h, P.move l p = P.act p h ∧ Q.move l q = Q.act q h := by
    intro l
    obtain ⟨h, hh⟩ := (P.principal p).2 (P.move l p)
    exact ⟨h, hh.symm, (hol l h).mp hh.symm⟩
  refine ⟨e, ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨h, hP, hQ⟩ := hloop (c o)
    have hp : m338φ P p (c o) h⁻¹ = p := by
      rw [m338φ_apply, P.equivariant, hP, P.assoc, mul_inv_cancel, P.unit]
    have hq : m338φ Q q (c o) h⁻¹ = q := by
      rw [m338φ_apply, Q.equivariant, hQ, Q.assoc, mul_inv_cancel, Q.unit]
    rw [← hp, he, hq]
  · intro y a g
    obtain ⟨k, rfl⟩ := (m338φ P p (c y)).surjective a
    rw [← m338φ_mul, he, he, m338φ_mul]
  · intro x y a b
    obtain ⟨k, rfl⟩ := (m338φ P p (c x)).surjective b
    obtain ⟨h, hP, hQ⟩ := hloop (c x ≫ a ≫ Groupoid.inv (c y))
    rw [m338_move P p (c x) (c y) a h k hP, he, he, m338_move Q q (c x) (c y) a h k hQ]
  · rintro e' ⟨h1, h2, h3⟩
    funext y
    apply Equiv.ext
    intro a
    obtain ⟨k, rfl⟩ := (m338φ P p (c y)).surjective a
    rw [he, m338φ_apply, h3, h2, h1, m338φ_apply]
