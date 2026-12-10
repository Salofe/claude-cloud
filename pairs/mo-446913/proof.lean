import OMAStatements.S_mo_446913
import Mathlib

namespace OMA.Helpers.Mo446913

theorem descend_homotopy {C X Y : Type*} [TopologicalSpace C] [TopologicalSpace X]
    [TopologicalSpace Y] (q : C(C, X)) (hq : Topology.IsQuotientMap q) (S : Set C)
    (hfib : ∀ a b, q a = q b → a = b ∨ (a ∈ S ∧ b ∈ S)) (f g : C(X, Y))
    (H : ContinuousMap.HomotopyRel (f.comp q) (g.comp q) S) : f.Homotopic g := by
  classical
  let F : unitInterval × X → Y := fun p => H (p.1, Classical.choose (hq.surjective p.2))
  have key : ∀ t a, F (t, q a) = H (t, a) := by
    intro t a
    have hc : q (Classical.choose (hq.surjective (q a))) = q a :=
      Classical.choose_spec (hq.surjective (q a))
    show H (t, Classical.choose (hq.surjective (q a))) = H (t, a)
    rcases hfib _ _ hc with h | ⟨h1, h2⟩
    · rw [h]
    · rw [H.eq_fst t h1, H.eq_fst t h2]
      simp only [ContinuousMap.comp_apply, hc]
  have hF : Continuous F := by
    apply hq.continuous_lift_prod_right
    exact H.continuous.congr (fun p => (key p.1 p.2).symm)
  refine ⟨{ toFun := F, continuous_toFun := hF, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro w
    obtain ⟨a, rfl⟩ := hq.surjective w
    show F (0, q a) = f (q a)
    rw [key, H.apply_zero]; rfl
  · intro w
    obtain ⟨a, rfl⟩ := hq.surjective w
    show F (1, q a) = g (q a)
    rw [key, H.apply_one]; rfl

end OMA.Helpers.Mo446913

open OMA.Helpers.Mo446913 OMA.S_mo_446913 in
theorem OMA.solution : type_of% @OMA.S_mo_446913.main := by
  intro X Y _ _ n _ x y q hq hb hfib f g hf hg heq
  let p : HomotopyGroup (Fin n) X x := Quotient.mk _ ⟨q, fun z hz => hb z hz⟩
  have h1 := congrFun heq p
  have h2 := Quotient.exact h1
  obtain ⟨H⟩ := h2
  exact descend_homotopy q hq _ hfib f g H
