import OMAStatements.S_mo_260694
import Mathlib

/-!
Proof idea: the relation gives `b * a * b⁻¹ = a ^ 2`, hence `b ^ k * a * (b ^ k)⁻¹ = a ^ (2 ^ k)` by
induction (conjugation commutes with powers). Then the second word collapses to
`a⁻¹ * a ^ N * a * (a ^ N)⁻¹ = 1`, and the first word equals `b ^ k * b⁻¹`. The map
`BS12 → Multiplicative ℤ` with `a ↦ 0`, `b ↦ 1` kills the relator, so `b ^ k = b` forces `k = 1`.
-/

namespace OMA.Helpers

open OMA.S_mo_260694

theorem bs12_conj_rel : b * a * b⁻¹ = a ^ 2 := by
  have h : PresentedGroup.mk ({rel} : Set (FreeGroup (Fin 2))) rel = 1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton rel)
  simp only [rel, map_mul, map_inv, map_pow] at h
  exact mul_inv_eq_one.mp h

theorem bs12_conj_pow (k : ℕ) : b ^ k * a * (b ^ k)⁻¹ = a ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : b ^ (k + 1) * a * (b ^ (k + 1))⁻¹ = b * (b ^ k * a * (b ^ k)⁻¹) * b⁻¹ := by group
    rw [e, ih, ← conj_pow, bs12_conj_rel, ← pow_mul, pow_succ, mul_comm]

theorem bs12_conj_pow_inv (k : ℕ) : b ^ k * a⁻¹ * (b ^ k)⁻¹ = (a ^ (2 ^ k))⁻¹ := by
  rw [← bs12_conj_pow k]; group

/-- The exponent sum in `b`, as a homomorphism to `Multiplicative ℤ`. -/
noncomputable def bs12_bsum : BS12 →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun i : Fin 2 => if i = 0 then (1 : Multiplicative ℤ)
    else Multiplicative.ofAdd 1) (by
      intro r hr
      rw [Set.mem_singleton_iff] at hr
      subst hr
      simp [rel])

theorem bs12_bsum_b : bs12_bsum b = Multiplicative.ofAdd 1 := by
  simp [bs12_bsum, b, PresentedGroup.toGroup.of]

end OMA.Helpers

open OMA.S_mo_260694 in
theorem OMA.solution : type_of% @OMA.S_mo_260694.main := by
  have hV : ∀ k : ℕ, a⁻¹ * b ^ k * a * (b ^ k)⁻¹ * a * b ^ k * a⁻¹ * (b ^ k)⁻¹ = 1 := by
    intro k
    have e : a⁻¹ * b ^ k * a * (b ^ k)⁻¹ * a * b ^ k * a⁻¹ * (b ^ k)⁻¹ =
        a⁻¹ * (b ^ k * a * (b ^ k)⁻¹) * a * (b ^ k * a⁻¹ * (b ^ k)⁻¹) := by group
    rw [e, OMA.Helpers.bs12_conj_pow, OMA.Helpers.bs12_conj_pow_inv]
    group
  refine ⟨fun k => ?_, hV⟩
  have e : a⁻¹ * b ^ k * a * (b ^ k)⁻¹ * a * b ^ k * a⁻¹ * b⁻¹ =
      (a⁻¹ * b ^ k * a * (b ^ k)⁻¹ * a * b ^ k * a⁻¹ * (b ^ k)⁻¹) * (b ^ k * b⁻¹) := by group
  rw [e, hV k, one_mul]
  constructor
  · intro h
    have h1 := congrArg OMA.Helpers.bs12_bsum h
    rw [map_mul, map_pow, map_inv, OMA.Helpers.bs12_bsum_b, map_one OMA.Helpers.bs12_bsum] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_mul, toAdd_pow, toAdd_inv, toAdd_ofAdd, toAdd_one] at h2
    simp at h2
    omega
  · rintro rfl
    simp
