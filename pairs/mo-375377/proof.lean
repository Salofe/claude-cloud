import OMAStatements.S_mo_375377

/-!
Proof for MathOverflow 375377 (as formalized). The evaluation map from a complex vector space to its
double dual is surjective exactly in finite dimension.

* Finite-dimensional spaces are free and finite, so they are reflexive (Mathlib's
  `IsReflexive.of_finite_of_free`), and evaluation is bijective.
* For `ℕ →₀ ℂ`, evaluation is injective because there is a basis. If it were also surjective, the
  space would be reflexive and hence finite-dimensional. Then the basis `Finsupp.basisSingleOne`
  would be indexed by a finite type, but `ℕ` is infinite.
-/

namespace OMA.Helpers

theorem dualeval375377_finite (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    Function.Surjective (Module.Dual.eval ℂ V) :=
  (Module.bijective_dual_eval ℂ V).2

theorem dualeval375377_infinite :
    ¬ Function.Surjective (Module.Dual.eval ℂ (ℕ →₀ ℂ)) := by
  intro hs
  have hinj : Function.Injective (Module.Dual.eval ℂ (ℕ →₀ ℂ)) :=
    (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ)).eval_injective
  have : Module.IsReflexive ℂ (ℕ →₀ ℂ) := ⟨⟨hinj, hs⟩⟩
  have hfd : FiniteDimensional ℂ (ℕ →₀ ℂ) := Module.instFiniteDimensionalOfIsReflexive ℂ _
  have hfin : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ))
  exact not_finite ℕ

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_375377.main :=
  ⟨fun V _ _ _ => OMA.Helpers.dualeval375377_finite V, OMA.Helpers.dualeval375377_infinite⟩
