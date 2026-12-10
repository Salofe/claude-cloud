import OMAStatements.S_mo_179214
import Mathlib

namespace OMA.Helpers

theorem m179_t2 {K E F : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F]
    [Module K F] (B : E →ₗ[K] F →ₗ[K] K) [TopologicalSpace K] [T2Space K] :
    T2Space (WeakBilin B) ↔ ∀ x : E, x ≠ 0 → ∃ y : F, B x y ≠ 0 := by
  have hind : Topology.IsInducing (fun (x : WeakBilin B) (y : F) => B x y) := ⟨rfl⟩
  constructor
  · intro hT x hx
    by_contra hcon
    push Not at hcon
    apply hx
    let xw : WeakBilin B := x
    have hins : Inseparable xw (0 : WeakBilin B) := by
      rw [← hind.inseparable_iff]
      have : (fun y : F => B x y) = fun y : F => B (0 : E) y := by
        funext y; rw [hcon y, map_zero]; rfl
      rw [this]
      rfl
    exact hins.eq
  · intro hsep
    have hinjE : ∀ a b : E, (fun y : F => B a y) = (fun y : F => B b y) → a = b := by
      intro a b hab
      by_contra hne
      have hne' : a - b ≠ 0 := sub_ne_zero.mpr hne
      obtain ⟨y, hy⟩ := hsep _ hne'
      apply hy
      have := congrFun hab y
      rw [map_sub, LinearMap.sub_apply, this, sub_self]
    have hinj : Function.Injective (fun (x : WeakBilin B) (y : F) => B x y) := hinjE
    exact (Topology.IsEmbedding.mk hind hinj).t2Space

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_179214.main := by
  intro K E F _ _ _ _ _ B
  have hL : (∀ x : E, x ≠ 0 → ∃ y : F, B x y ≠ 0) ↔ B.SeparatingLeft := by
    constructor
    · intro h x hx
      by_contra hne
      obtain ⟨y, hy⟩ := h x hne
      exact hy (hx y)
    · intro h x hx
      by_contra hcon
      push Not at hcon
      exact hx (h x hcon)
  have hR : (∀ y : F, y ≠ 0 → ∃ x : E, B x y ≠ 0) ↔ B.SeparatingRight := by
    constructor
    · intro h y hy
      by_contra hne
      obtain ⟨x, hx⟩ := h y hne
      exact hx (hy x)
    · intro h y hy
      by_contra hcon
      push Not at hcon
      exact hy (h y hcon)
  refine ⟨?_, ?_⟩
  · show (_ ∧ _) ↔ B.SeparatingLeft ∧ B.SeparatingRight
    rw [hL, hR]
  · intro _ _
    show (_ ∧ _) ↔ _
    rw [m179_t2 B, m179_t2 B.flip]
    simp only [LinearMap.flip_apply]
