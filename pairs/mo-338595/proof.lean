import OMAStatements.S_mo_338595
import Mathlib

/-! Fix a path `γ y : o ⟶ y` for each object. Every element of `P.F y` is uniquely
`P.move (γ y) (P.act p k)`, and we send it to `Q.move (γ y) (Q.act q k)`. Equivariance is immediate;
compatibility with an arrow `x ⟶ y` reduces to the loop `γ x ≫ a ≫ (γ y)⁻¹`, where the two
holonomies agree by hypothesis (this also gives `e o p = q`). Conversely any such family is forced
to take these values. -/

open CategoryTheory OMA.S_mo_338595

namespace OMA.Helpers

universe u v w t

variable {X : Type u} [Groupoid.{v} X] {G : Type w} [Group G]

noncomputable def psi338595 (P : Transport.{u,v,w,t} X G) {o y : X} (p : P.F o) (γ : o ⟶ y) :
    G ≃ P.F y :=
  (Equiv.ofBijective (P.act p) (P.principal p)).trans (P.move γ)

theorem psi_apply338595 (P : Transport.{u,v,w,t} X G) {o y : X} (p : P.F o) (γ : o ⟶ y) (k : G) :
    psi338595 P p γ k = P.move γ (P.act p k) := rfl

theorem psi_mul338595 (P : Transport.{u,v,w,t} X G) {o y : X} (p : P.F o) (γ : o ⟶ y) (k g : G) :
    P.act (psi338595 P p γ k) g = psi338595 P p γ (k * g) := by
  rw [psi_apply338595, psi_apply338595, ← P.equivariant, P.assoc]

theorem psi_loop338595 (P : Transport.{u,v,w,t} X G) {o y : X} (p : P.F o) (γ : o ⟶ y)
    (l : o ⟶ o) (h k : G) (hl : P.move l p = P.act p h) :
    P.move (l ≫ γ) (P.act p k) = psi338595 P p γ (h * k) := by
  rw [P.comp, P.equivariant, hl, P.assoc, psi_apply338595]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_338595.main := by
  intro X _ G _ P Q o conn p q hol
  let γ : ∀ y, o ⟶ y := fun y => Classical.choice (conn y)
  have loop : ∀ l : o ⟶ o, ∃ h, P.move l p = P.act p h ∧ Q.move l q = Q.act q h := by
    intro l
    obtain ⟨h, hh⟩ := (P.principal p).2 (P.move l p)
    exact ⟨h, hh.symm, (hol l h).mp hh.symm⟩
  let e : ∀ y, P.F y ≃ Q.F y := fun y => (psi338595 P p (γ y)).symm.trans (psi338595 Q q (γ y))
  have he : ∀ y k, e y (psi338595 P p (γ y) k) = psi338595 Q q (γ y) k := by
    intro y k
    simp [e]
  have hrep : ∀ y (a : P.F y), ∃ k, a = psi338595 P p (γ y) k :=
    fun y a => ⟨(psi338595 P p (γ y)).symm a, by simp⟩
  -- transport of the basepoint representative along an arrow
  have hmove : ∀ x y (a : x ⟶ y) k, ∃ h,
      P.move a (psi338595 P p (γ x) k) = psi338595 P p (γ y) (h * k) ∧
      Q.move a (psi338595 Q q (γ x) k) = psi338595 Q q (γ y) (h * k) := by
    intro x y a k
    obtain ⟨h, hP, hQ⟩ := loop (γ x ≫ a ≫ Groupoid.inv (γ y))
    have hl : (γ x ≫ a ≫ Groupoid.inv (γ y)) ≫ γ y = γ x ≫ a := by
      simp only [Category.assoc, Groupoid.inv_comp, Category.comp_id]
    refine ⟨h, ?_, ?_⟩
    · rw [← psi_loop338595 P p (γ y) _ h k hP, hl, P.comp, psi_apply338595]
    · rw [← psi_loop338595 Q q (γ y) _ h k hQ, hl, Q.comp, psi_apply338595]
  refine ⟨e, ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨h, hP, hQ⟩ := loop (γ o)
    have hp : psi338595 P p (γ o) h⁻¹ = p := by
      rw [psi_apply338595, P.equivariant, hP, P.assoc, mul_inv_cancel, P.unit]
    conv_lhs => rw [← hp]
    rw [he, psi_apply338595, Q.equivariant, hQ, Q.assoc, mul_inv_cancel, Q.unit]
  · intro y a g
    obtain ⟨k, rfl⟩ := hrep y a
    rw [psi_mul338595, he, he, psi_mul338595]
  · intro x y a b
    obtain ⟨k, rfl⟩ := hrep x b
    obtain ⟨h, hP, hQ⟩ := hmove x y a k
    rw [hP, he, he, hQ]
  · rintro e' ⟨h1, h2, h3⟩
    funext y
    ext a
    obtain ⟨k, rfl⟩ := hrep y a
    rw [he, psi_apply338595, h3, h2, h1, psi_apply338595]
