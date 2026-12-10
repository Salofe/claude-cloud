import OMAStatements.S_mo_218327
import Mathlib

/-! The retraction sends `(y, γ)` to `k (1, y)`. Homotopies: `t ↦ k (t, y)` on the fibre, and
`s ↦ (k (s, y), u ↦ h (s, γ u))` on the homotopy fibre. -/

namespace OMA.Helpers

open scoped unitInterval
open OMA.S_mo_218327

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]

noncomputable def pathPush218327 (f : C(Y,X)) (x : X) (h : C(I × X,X)) :
    C(I × HF f x, C(I,X)) :=
  ContinuousMap.curry ⟨fun q : (I × HF f x) × I => h (q.1.1, q.1.2.1.2 q.2), by fun_prop⟩

theorem fib218327 (f : C(Y,X)) (x : X) (h : C(I × X,X)) (k : C(I × Y,Y))
    (h0 : ∀ z, h (0,z) = z) (h1 : ∀ z, h (1,z) = x) (hx : ∀ t, h (t,x) = x)
    (k0 : ∀ y, k (0,y) = y) (hfk : ∀ t y, f (k (t,y)) = h (t,f y)) :
    ∃ r : C(HF f x, Fib f x), (r.comp (cmp f x)).Homotopic (ContinuousMap.id _) ∧
      ((cmp f x).comp r).Homotopic (ContinuousMap.id _) := by
  let r : C(HF f x, Fib f x) :=
    ⟨fun p => ⟨k (1, p.1.1), by rw [hfk, h1]⟩, by fun_prop⟩
  refine ⟨r, ?_, ?_⟩
  · refine ContinuousMap.Homotopic.symm ⟨?_⟩
    exact
      { toFun := fun q => ⟨k (q.1, q.2.1), by rw [hfk, q.2.2, hx]⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun y => Subtype.ext (k0 y.1)
        map_one_left := fun y => rfl }
  · refine ContinuousMap.Homotopic.symm ⟨?_⟩
    exact
      { toFun := fun q => ⟨(k (q.1, q.2.1.1), pathPush218327 f x h q), by
            simp only [pathPush218327, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
            rw [q.2.2.1, hfk], by
            simp only [pathPush218327, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
            rw [q.2.2.2, hx]⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact Continuous.prodMk (by fun_prop) (pathPush218327 f x h).continuous
        map_zero_left := fun p => by
          apply Subtype.ext
          refine Prod.ext (k0 _) ?_
          ext u
          simp [pathPush218327, h0]
        map_one_left := fun p => by
          apply Subtype.ext
          refine Prod.ext rfl ?_
          ext u
          simp [pathPush218327, h1, OMA.S_mo_218327.cmp, r] }

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_218327.main := by
  intro Y X _ _ f x h k h0 h1 hx k0 hfk
  exact OMA.Helpers.fib218327 f x h k h0 h1 hx k0 hfk
