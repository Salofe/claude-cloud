import OMAStatements.S_mo_151590
import Mathlib

namespace OMA.Helpers

open CategoryTheory Opposite Simplicial

universe u

noncomputable def m151590phi {A : SSet.{u}} (a b : A _⦋0⦌) :
    (SSet.truncation 0).obj Δ[1] ⟶ (SSet.truncation 0).obj A where
  app X := ↾fun α => A.map (SimplexCategory.const X.unop.obj ⦋0⦌ 0).op
    (if (SSet.stdSimplex.objEquiv α).toOrderHom 0 = 0 then a else b)
  naturality X Y f := by
    ext α
    have hX : (unop X).obj.len = 0 := by have := (unop X).property; omega
    have hY : (unop Y).obj.len = 0 := by have := (unop Y).property; omega
    have h0 : (SSet.stdSimplex.objEquiv (((SSet.truncation 0).obj Δ[1]).map f α)).toOrderHom 0
        = (SSet.stdSimplex.objEquiv α).toOrderHom 0 := by
      change (SSet.stdSimplex.objEquiv α).toOrderHom (f.unop.hom.toOrderHom 0) = _
      congr 1
      apply Fin.ext
      have := (f.unop.hom.toOrderHom 0).isLt
      simp only [Fin.val_zero]
      omega
    change A.map _ (if (SSet.stdSimplex.objEquiv (((SSet.truncation 0).obj Δ[1]).map f α)).toOrderHom 0 = 0 then a else b) = A.map _ (A.map _ _)
    rw [h0, ← Functor.map_comp_apply]
    congr 1


theorem m151590tr_eq {A B : SSet.{u}} (g : A ⟶ B) (a b : A _⦋0⦌)
    (hab : g.app _ a = g.app _ b) :
    m151590phi a b ≫ (SSet.truncation 0).map g =
      (SSet.truncation 0).map (SSet.yonedaEquiv.symm
        (A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a)) ≫ (SSet.truncation 0).map g := by
  ext X α
  have hn : ∀ (u : X.unop.obj ⟶ ⦋0⦌) (z : A _⦋0⦌), g.app _ (A.map u.op z) = B.map u.op (g.app _ z) :=
    fun u z => NatTrans.naturality_apply g u.op z
  change g.app _ (A.map _ _) = g.app _ (A.map _ (A.map _ a))
  rw [← Functor.map_comp_apply,
    show ((SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ≫ Quiver.Hom.op α.down) =
      (SimplexCategory.const X.unop.obj ⦋0⦌ 0).op from Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
  erw [hn, hn]
  split_ifs
  · rfl
  · rw [hab]

theorem m151590phi_ev {A : SSet.{u}} (a b : A _⦋0⦌) (v : ⦋0⦌ ⟶ ⦋1⦌) :
    ((m151590phi a b).app (op ⟨⦋0⦌, le_rfl⟩)) (SSet.stdSimplex.objEquiv.{u}.symm v) =
      if v.toOrderHom 0 = 0 then a else b := by
  change A.map _ (if (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm v)).toOrderHom 0 = 0
    then a else b) = _
  rw [Equiv.apply_symm_apply,
    show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
  simp

theorem m151590key {A B : SSet.{u}} (g : A ⟶ B)
    (h : IsPullback (((SSet.coskAdj 0).unit.app A).app (op ⦋1⦌)) (g.app (op ⦋1⦌))
      (((SSet.cosk 0).map g).app (op ⦋1⦌)) (((SSet.coskAdj 0).unit.app B).app (op ⦋1⦌)))
    (a b : A _⦋0⦌) (hab : g.app _ a = g.app _ b) :
    ∃ y : A _⦋1⦌, A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op y = a ∧
      A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op y = b := by
  let adj := SSet.coskAdj.{u} 0
  let c := SSet.yonedaEquiv (adj.homEquiv _ _ (m151590phi a b))
  let ya := A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a
  have rep : ∀ y : A _⦋1⦌, (adj.unit.app A).app (op ⦋1⦌) y =
      SSet.yonedaEquiv (adj.homEquiv _ _ ((SSet.truncation 0).map (SSet.yonedaEquiv.symm y))) := by
    intro y
    rw [Adjunction.homEquiv_unit, Adjunction.unit_naturality, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  have hc : ((SSet.cosk 0).map g).app (op ⦋1⦌) c =
      ((SSet.coskAdj 0).unit.app B).app (op ⦋1⦌) (g.app _ ya) := by
    have e1 : ((SSet.coskAdj 0).unit.app B).app (op ⦋1⦌) (g.app _ ya) =
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm ya ≫ g ≫ adj.unit.app B) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have e2 : SSet.yonedaEquiv.symm ya ≫ adj.unit.app A =
        adj.homEquiv _ _ ((SSet.truncation 0).map (SSet.yonedaEquiv.symm ya)) := by
      rw [Adjunction.homEquiv_unit, Adjunction.unit_naturality]
    rw [e1, ← Adjunction.unit_naturality, ← Category.assoc, e2,
      ← Adjunction.homEquiv_naturality_right, ← m151590tr_eq g a b hab,
      Adjunction.homEquiv_naturality_right]
    rfl
  obtain ⟨y, hy, -⟩ := CategoryTheory.Limits.Types.exists_of_isPullback h c _ hc
  rw [rep] at hy
  have hφ := (adj.homEquiv _ _).injective (SSet.yonedaEquiv.injective hy)
  have ev : ∀ v : ⦋0⦌ ⟶ ⦋1⦌, A.map v.op y =
      ((m151590phi a b).app (op ⟨⦋0⦌, le_rfl⟩)) (SSet.stdSimplex.objEquiv.symm v) := by
    intro v
    rw [← hφ]
    rfl
  refine ⟨y, ?_, ?_⟩
  · rw [ev, m151590phi_ev]
    simp [SimplexCategory.const]
  · rw [ev, m151590phi_ev]
    simp [SimplexCategory.const]

end OMA.Helpers

namespace OMA.Helpers

open CategoryTheory AlgebraicGeometry Opposite Simplicial

universe u

theorem m151590neg (hmain : ∀ (J : GrothendieckTopology Scheme.{u})
    {R S : CosimplicialObject CommRingCat.{u}} (f : R ⟶ S),
    OMA.S_mo_151590.IsCocartesian f → OMA.S_mo_151590.CoversInDegreeZero J (OMA.S_mo_151590.specMap f) →
      OMA.S_mo_151590.IsHeightZeroHypercover J (OMA.S_mo_151590.specMap f)) : False := by
  let R0 : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℤ)
  let S0 : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℤ × ULift.{u} ℤ)
  let f0 : R0 ⟶ S0 := CommRingCat.ofHom ((RingHom.id _).prod (RingHom.id _))
  let p1 : S0 ⟶ R0 := CommRingCat.ofHom (RingHom.fst _ _)
  let p2 : S0 ⟶ R0 := CommRingCat.ofHom (RingHom.snd _ _)
  have h1 : f0 ≫ p1 = 𝟙 _ := by ext; rfl
  have h2 : f0 ≫ p2 = 𝟙 _ := by ext; rfl
  have hp : p1 ≠ p2 := by
    intro h
    have := congrArg (fun q => q.hom ((⟨1⟩, ⟨0⟩) : ULift.{u} ℤ × ULift.{u} ℤ)) h
    change ((⟨1⟩ : ULift.{u} ℤ)) = ⟨0⟩ at this
    exact absurd (congrArg ULift.down this) (by norm_num)
  let R : CosimplicialObject CommRingCat.{u} := (Functor.const _).obj R0
  let S : CosimplicialObject CommRingCat.{u} := (Functor.const _).obj S0
  let f : R ⟶ S := (Functor.const _).map f0
  have hcoc : OMA.S_mo_151590.IsCocartesian f := fun n m α => IsPushout.id_vert f0
  have hcov : OMA.S_mo_151590.CoversInDegreeZero ⊤ (OMA.S_mo_151590.specMap f) :=
    GrothendieckTopology.top_covering
  have h := (hmain ⊤ f hcoc hcov).2 0 (Spec R0)
  let H := coyoneda.obj (op (Spec R0))
  let YT : SSet.{u} := (S.op ⋙ Scheme.Spec) ⋙ H
  let XT : SSet.{u} := (R.op ⋙ Scheme.Spec) ⋙ H
  let gT : YT ⟶ XT := Functor.whiskerRight (OMA.S_mo_151590.specMap f) H
  let a : YT _⦋0⦌ := Spec.map p1
  let b : YT _⦋0⦌ := Spec.map p2
  have hab : gT.app _ a = gT.app _ b := by
    change Spec.map p1 ≫ Spec.map f0 = Spec.map p2 ≫ Spec.map f0
    rw [← Spec.map_comp, ← Spec.map_comp, h1, h2]
  obtain ⟨y, hy1, hy2⟩ := OMA.Helpers.m151590key gT h a b hab
  have e1 : y = a := by
    rw [← hy1]
    change y = y ≫ Spec.map (𝟙 S0)
    rw [Spec.map_id]
    exact (Category.comp_id (X := Spec R0) (Y := Spec S0) y).symm
  have e2 : y = b := by
    rw [← hy2]
    change y = y ≫ Spec.map (𝟙 S0)
    rw [Spec.map_id]
    exact (Category.comp_id (X := Spec R0) (Y := Spec S0) y).symm
  exact hp (Spec.map_injective (show Spec.map p1 = Spec.map p2 from e1.symm.trans e2))

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151590.main) :=
  fun hmain => OMA.Helpers.m151590neg hmain
