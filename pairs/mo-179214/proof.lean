import OMAStatements.S_mo_179214
import Mathlib

/-!
Proof of the statement for MathOverflow 179214 (separating dual pairs).

1. "Every nonzero `x` has a `y` with `B x y ≠ 0`" is the contrapositive of left separation
   (`B x y = 0` for all `y` forces `x = 0`); the right side is left separation of `B.flip`.
   Together they are `B.Nondegenerate`.
2. The weak topology of `B` is induced by `x ↦ (y ↦ B x y)`. If `B` separates on the left this map
   is injective, so it is an embedding into a product of Hausdorff spaces and the weak topology is
   Hausdorff. Conversely, if `B x y = 0` for all `y`, then `x` and `0` have the same image under the
   inducing map, so they are inseparable, and in a Hausdorff space this forces `x = 0`.
-/

namespace OMA.Helpers

variable {K E F : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

/-- Left separation in the "exists a witness" form. -/
theorem sepLeft179214 (B : E →ₗ[K] F →ₗ[K] K) :
    (∀ x : E, x ≠ 0 → ∃ y : F, B x y ≠ 0) ↔ B.SeparatingLeft := by
  constructor
  · intro h x hx
    by_contra hne
    obtain ⟨y, hy⟩ := h x hne
    exact hy (hx y)
  · intro h x hx
    by_contra hall
    push Not at hall
    exact hx (h x hall)

/-- A weak topology is Hausdorff exactly when the pairing separates points on that side. -/
theorem t2_179214 [TopologicalSpace K] [T2Space K] (B : E →ₗ[K] F →ₗ[K] K) :
    T2Space (WeakBilin B) ↔ B.SeparatingLeft := by
  constructor
  · intro hT x hx
    have hind : Topology.IsInducing (fun (z : WeakBilin B) y => B z y) := ⟨rfl⟩
    have hins : Inseparable (X := WeakBilin B) x 0 := by
      apply hind.inseparable_iff.mp
      have : (fun y => B x y) = (fun y => B (0 : E) y) := by
        funext y; rw [hx y, map_zero, LinearMap.zero_apply]
      exact this ▸ Inseparable.refl _
    exact hins.eq
  · intro hS
    have hinj : Function.Injective B := by
      intro x x' hxx
      have : x - x' = 0 := hS _ (fun y => by
        rw [map_sub, LinearMap.sub_apply, hxx, sub_self])
      exact sub_eq_zero.1 this
    exact (WeakBilin.isEmbedding hinj).t2Space

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_179214.main := by
  intro K E F _ _ _ _ _ B
  have h1 := OMA.Helpers.sepLeft179214 B
  have h2 : (∀ y : F, y ≠ 0 → ∃ x : E, B x y ≠ 0) ↔ B.SeparatingRight := by
    rw [← LinearMap.flip_separatingLeft]
    exact OMA.Helpers.sepLeft179214 B.flip
  refine ⟨?_, fun {_} {_} => ?_⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2, OMA.Helpers.t2_179214, OMA.Helpers.t2_179214, LinearMap.flip_separatingLeft]
