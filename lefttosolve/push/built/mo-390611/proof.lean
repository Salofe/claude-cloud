import OMAStatements.S_mo_390611
import Mathlib

-- Proof of mo-390611: a universal arrow to a representable exists iff the global sections are small.

namespace OMA.Helpers
open CategoryTheory
universe u

section
variable (F : CommRingCat.{u} ⥤ Type u)

def g390Sub : Subring (∀ R : CommRingCat.{u}, F.obj R → R) where
  carrier := {φ | ∀ (R R' : CommRingCat.{u}) (g : R ⟶ R') (x : F.obj R),
    φ R' (F.map g x) = g.hom (φ R x)}
  zero_mem' := by intro R R' g x; simp
  one_mem' := by intro R R' g x; simp
  add_mem' := by
    intro a b ha hb R R' g x
    simp only [Pi.add_apply, map_add]
    rw [ha R R' g x, hb R R' g x]
  mul_mem' := by
    intro a b ha hb R R' g x
    simp only [Pi.mul_apply, map_mul]
    rw [ha R R' g x, hb R R' g x]
  neg_mem' := by
    intro a ha R R' g x
    simp only [Pi.neg_apply, map_neg]
    rw [ha R R' g x]

def g390toNat (φ : g390Sub F) : F ⟶ forget CommRingCat.{u} where
  app R := TypeCat.ofHom (fun x => φ.1 R x)
  naturality R R' g := by
    ext x
    exact φ.2 R R' g x

lemma g390toNat_inj : Function.Injective (g390toNat F) := by
  intro a b h
  apply Subtype.ext
  funext R x
  exact congrArg (fun τ : F ⟶ forget CommRingCat.{u} => τ.app R x) h

lemma g390_fwd [Small.{u} (F ⟶ forget CommRingCat.{u})] :
    ∃ (A : CommRingCat.{u}) (η : F ⟶ coyoneda.obj (Opposite.op A)),
      ∀ (S : CommRingCat.{u}) (α : F ⟶ coyoneda.obj (Opposite.op S)),
        ∃! f : S ⟶ A, η ≫ coyoneda.map (Quiver.Hom.op f) = α := by
  have : Small.{u} (g390Sub F) := small_of_injective (g390toNat_inj F)
  let T := g390Sub F
  let ev : ∀ (R : CommRingCat.{u}) (x : F.obj R), T →+* R := fun R x =>
    (Pi.evalRingHom _ x).comp ((Pi.evalRingHom (fun R : CommRingCat.{u} => F.obj R → R) R).comp T.subtype)
  have hev : ∀ R x (t : T), ev R x t = t.1 R x := fun _ _ _ => rfl
  refine ⟨CommRingCat.of (Shrink.{u} T), ?_, ?_⟩
  · exact
    { app := fun R => TypeCat.ofHom (fun x => CommRingCat.ofHom ((ev R x).comp (Shrink.ringEquiv T).toRingHom))
      naturality := by
        intro R R' g
        apply ConcreteCategory.hom_ext
        intro x
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro a
        exact ((Shrink.ringEquiv T) a).2 R R' g x }
  · intro S α
    let ψ : S →+* T :=
      { toFun := fun s => ⟨fun R x => (α.app R x).hom s, by
          intro R R' g x
          have := NatTrans.naturality_apply α g x
          show (α.app R' (F.map g x)).hom s = g.hom ((α.app R x).hom s)
          rw [this]
          rfl⟩
        map_one' := by apply Subtype.ext; funext R x; simp
        map_mul' := by intro a b; apply Subtype.ext; funext R x; simp
        map_zero' := by apply Subtype.ext; funext R x; simp
        map_add' := by intro a b; apply Subtype.ext; funext R x; simp }
    have hψ : ∀ s R x, (ψ s).1 R x = (α.app R x).hom s := fun _ _ _ => rfl
    refine ⟨CommRingCat.ofHom ((Shrink.ringEquiv T).symm.toRingHom.comp ψ), ?_, ?_⟩
    · apply NatTrans.ext
      funext R
      apply ConcreteCategory.hom_ext
      intro x
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro s
      show ev R x ((Shrink.ringEquiv T) ((Shrink.ringEquiv T).symm (ψ s))) = _
      rw [RingEquiv.apply_symm_apply]
      rfl
    · intro f' hf'
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro s
      show f'.hom s = (Shrink.ringEquiv T).symm (ψ s)
      rw [RingEquiv.eq_symm_apply]
      apply Subtype.ext
      funext R x
      have h2 := congrArg (fun τ : F ⟶ coyoneda.obj (Opposite.op S) => (τ.app R x).hom s) hf'
      simpa [hev, hψ] using h2

def g390ev (A : CommRingCat.{u}) (η : F ⟶ coyoneda.obj (Opposite.op A)) (a : A) :
    F ⟶ forget CommRingCat.{u} where
  app R := TypeCat.ofHom (fun x => (η.app R x).hom a)
  naturality R R' g := by
    apply ConcreteCategory.hom_ext
    intro x
    show (η.app R' (F.map g x)).hom a = g.hom ((η.app R x).hom a)
    rw [NatTrans.naturality_apply η g x]
    rfl

lemma g390_bwd (A : CommRingCat.{u}) (η : F ⟶ coyoneda.obj (Opposite.op A))
    (huniv : ∀ (S : CommRingCat.{u}) (α : F ⟶ coyoneda.obj (Opposite.op S)),
        ∃! f : S ⟶ A, η ≫ coyoneda.map (Quiver.Hom.op f) = α) :
    Small.{u} (F ⟶ forget CommRingCat.{u}) := by
  have hs : Function.Surjective (g390ev F A η) := by
    intro β
    let P : CommRingCat.{u} := CommRingCat.of (FreeCommRing PUnit.{u+1})
    let α : F ⟶ coyoneda.obj (Opposite.op P) :=
      { app := fun R => TypeCat.ofHom (fun x =>
          CommRingCat.ofHom (FreeCommRing.lift (fun _ => β.app R x)))
        naturality := by
          intro R R' g
          apply ConcreteCategory.hom_ext
          intro x
          apply CommRingCat.hom_ext
          apply FreeCommRing.hom_ext
          intro t
          show (FreeCommRing.lift fun _ => β.app R' (F.map g x)) (FreeCommRing.of t) =
            g.hom ((FreeCommRing.lift fun _ => β.app R x) (FreeCommRing.of t))
          rw [FreeCommRing.lift_of, FreeCommRing.lift_of, NatTrans.naturality_apply β g x]
          rfl }
    obtain ⟨f, hf, -⟩ := huniv P α
    refine ⟨f.hom (FreeCommRing.of PUnit.unit), ?_⟩
    apply NatTrans.ext
    funext R
    apply ConcreteCategory.hom_ext
    intro x
    have h2 := congrArg (fun τ : F ⟶ coyoneda.obj (Opposite.op P) =>
      (τ.app R x).hom (FreeCommRing.of PUnit.unit)) hf
    show (η.app R x).hom (f.hom (FreeCommRing.of PUnit.unit)) = β.app R x
    exact h2.trans (FreeCommRing.lift_of _ _)
  exact small_of_surjective hs

end
end OMA.Helpers

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_390611.main := by
  intro F
  constructor
  · intro h
    exact OMA.Helpers.g390_fwd F
  · rintro ⟨A, η, h⟩
    exact OMA.Helpers.g390_bwd F A η h

