import OMAStatements.S_mo_456040
import Mathlib

/-! A composable chain in a preorder is a monotone map (functors into a thin category are determined by
their objects), naturally in the simplex, so the nerve is isomorphic to `chains`. An isomorphism of
simplicial sets induces a homeomorphism of the realizations (charts are carried to charts). The
nondegenerate simplices of the nerve of a partial order are the strictly monotone chains
(Mathlib's `PartialOrder.mem_nerve_nonDegenerate_iff_strictMono`). -/

namespace OMA.Helpers

open CategoryTheory Simplicial Opposite OMA.S_mo_456040

universe u

/-- A composable chain in a preorder is the same as a monotone map. -/
def arrowsEquiv456040 (P : Type u) [Preorder P] (n : ℕ) :
    ComposableArrows P n ≃ (Fin (n + 1) →o P) where
  toFun F := ⟨F.obj, fun i j h => leOfHom (F.map (homOfLE h))⟩
  invFun g := g.monotone.functor
  left_inv F := CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
  right_inv g := rfl

def nerveIso456040 (P : Type u) [Preorder P] : nerve P ≅ chains P :=
  NatIso.ofComponents (fun Δ => (arrowsEquiv456040 P Δ.unop.len).toIso) (by
    intro Δ Δ' f
    rfl)

theorem chart_cont456040 (S : SSet.{u}) (n : ℕ) (c : S.obj (op (SimplexCategory.mk n))) :
    Continuous (chart S n c) := by
  apply continuous_iSup_rng (i := n)
  apply continuous_iSup_rng (i := c)
  exact continuous_coinduced_rng

def realMap456040 {S T : SSet.{u}} (φ : S ⟶ T) : Realization S → Realization T :=
  Quot.lift (fun p => chart T p.1 (φ.app _ p.2.1) p.2.2) (by
    rintro _ _ ⟨n, m, f, c, a⟩
    show chart T n (φ.app _ (S.map f.op c)) a = chart T m (φ.app _ c) (pushWeights f.toOrderHom a)
    rw [NatTrans.naturality_apply φ f.op c]
    exact Quot.sound (Gluing.reindex n m f _ a))

theorem realMap_cont456040 {S T : SSet.{u}} (φ : S ⟶ T) : Continuous (realMap456040 φ) := by
  apply continuous_iSup_dom.mpr
  intro n
  apply continuous_iSup_dom.mpr
  intro c
  rw [continuous_coinduced_dom]
  exact chart_cont456040 T n (φ.app _ c)

theorem realMap_comp456040 {S T : SSet.{u}} (e : S ≅ T) (x : Realization S) :
    realMap456040 e.inv (realMap456040 e.hom x) = x := by
  induction x using Quot.ind with
  | mk p =>
    obtain ⟨n, c, a⟩ := p
    show chart S n (e.inv.app _ (e.hom.app _ c)) a = chart S n c a
    rw [Iso.hom_inv_id_app_apply]

def realHomeo456040 {S T : SSet.{u}} (e : S ≅ T) : Realization S ≃ₜ Realization T where
  toFun := realMap456040 e.hom
  invFun := realMap456040 e.inv
  left_inv := realMap_comp456040 e
  right_inv := realMap_comp456040 e.symm
  continuous_toFun := realMap_cont456040 _
  continuous_invFun := realMap_cont456040 _

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_456040.main := by
  refine ⟨fun P _ => ⟨⟨OMA.Helpers.nerveIso456040 P⟩,
    ⟨OMA.Helpers.realHomeo456040 (OMA.Helpers.nerveIso456040 P)⟩⟩, ?_⟩
  intro P _ n c
  exact PartialOrder.mem_nerve_nonDegenerate_iff_strictMono c
