import OMAStatements.S_mo_383430
import Mathlib

/-! Linear algebra with `J² = -1`, the curvature identity, Leibniz rule and the Stokes pairing. -/

namespace OMA.Helpers

open OMA.S_mo_383430

variable {L T : Type*} [LieRing L] [LieAlgebra ℝ L] [AddCommGroup T] [Module ℝ T]

theorem holo383430_mem (A : CovariantData L T) (p : L × L) :
    p ∈ holomorphicStab A ↔ A.D p.1 + A.J (A.D p.2) = 0 := by
  simp [holomorphicStab, LinearMap.mem_ker]

theorem compact383430_mem (A : CovariantData L T) (u : L) :
    u ∈ compactStab A ↔ A.D u = 0 := by
  simp [compactStab, LinearMap.mem_ker]

theorem holo383430_J (A : CovariantData L T) {u v : L} (h : A.D u + A.J (A.D v) = 0) :
    A.J (A.D u) = A.D v := by
  have h1 : A.D u = -A.J (A.D v) := eq_neg_of_add_eq_zero_left h
  rw [h1, map_neg, A.complex, neg_neg]

theorem stab383430 (A : CovariantData L T) (hf : A.D A.f = 0) :
    (∀ p : L × L, p.1 ∈ compactStab A ∧ p.2 ∈ compactStab A ↔
      p ∈ holomorphicStab A ∧ (p.1, -p.2) ∈ holomorphicStab A) ∧
    (∀ (b₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (b₁ : T →ₗ[ℝ] T →ₗ[ℝ] ℝ),
      (∀ a, 0 ≤ b₁ a a) → (∀ a, b₁ a a = 0 → a = 0) →
      (∀ u a, b₁ (A.D u) (A.J a) = b₀ u (A.E a)) →
      (∀ p : L × L, p.1 ∈ compactStab A ∧ p.2 ∈ compactStab A ↔
        p ∈ holomorphicStab A ∧ ⁅A.f, p.1⁆ = 0 ∧ ⁅A.f, p.2⁆ = 0) ∧
      (∀ p ∈ holomorphicStab A,
        (-⁅A.f, p.2⁆, ⁅A.f, p.1⁆) ∈ holomorphicStab A ∧
        b₀ p.1 (-⁅A.f, p.2⁆) + b₀ p.2 ⁅A.f, p.1⁆ =
          b₁ (A.D p.1) (A.D p.1) + b₁ (A.D p.2) (A.D p.2))) := by
  refine ⟨fun p => ?_, fun b₀ b₁ hpos hdef hst => ⟨fun p => ?_, fun p hp => ?_⟩⟩
  · obtain ⟨u, v⟩ := p
    simp only [holo383430_mem, compact383430_mem, map_neg]
    constructor
    · rintro ⟨hu, hv⟩; simp [hu, hv]
    · rintro ⟨h1, h2⟩
      have hs : A.D u + A.D u = 0 := by
        have := congrArg₂ (· + ·) h1 h2
        simp only [add_zero] at this
        rw [← this]; abel
      have hu : (2:ℝ) • A.D u = 0 := by rw [two_smul]; exact hs
      have hu' : A.D u = 0 := (smul_eq_zero.mp hu).resolve_left two_ne_zero
      rw [hu', zero_add] at h1
      have := congrArg A.J h1
      rw [A.complex, map_zero, neg_eq_zero] at this
      exact ⟨hu', this⟩
  · obtain ⟨u, v⟩ := p
    simp only [holo383430_mem, compact383430_mem]
    constructor
    · rintro ⟨hu, hv⟩
      refine ⟨by simp [hu, hv], ?_, ?_⟩
      · rw [← A.curvature, hu, map_zero]
      · rw [← A.curvature, hv, map_zero]
    · rintro ⟨h, hfu, hfv⟩
      have hJ := holo383430_J A h
      have h1 : A.D u = -A.J (A.D v) := eq_neg_of_add_eq_zero_left h
      have key : b₁ (A.D u) (A.J (A.D v)) = 0 := by rw [hst, A.curvature, hfv, map_zero]
      have hJv : A.J (A.D v) = - A.D u := by rw [h1, neg_neg]
      rw [hJv, map_neg] at key
      have hu : A.D u = 0 := hdef _ (by simpa using key)
      refine ⟨hu, ?_⟩
      rw [← hJ, hu, map_zero]
  · obtain ⟨u, v⟩ := p
    rw [holo383430_mem] at hp ⊢
    have hJ := holo383430_J A hp
    have h1 : A.D u = -A.J (A.D v) := eq_neg_of_add_eq_zero_left hp
    simp only
    refine ⟨?_, ?_⟩
    · rw [map_neg, A.leibniz, A.leibniz, hf, map_zero, map_zero, sub_zero, sub_zero,
        ← A.equivariant, hJ, neg_add_cancel]
    · have e1 : b₀ u ⁅A.f, v⁆ = - b₁ (A.D u) (A.D u) := by
        have hJv : A.J (A.D v) = - A.D u := by rw [h1, neg_neg]
        rw [← A.curvature, ← hst, hJv, map_neg]
      have e2 : b₀ v ⁅A.f, u⁆ = b₁ (A.D v) (A.D v) := by
        rw [← A.curvature, ← hst, hJ]
      rw [map_neg, e1, e2, neg_neg]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_383430.main := by
  intro L T _ _ _ _ A hf
  exact OMA.Helpers.stab383430 A hf
