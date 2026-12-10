import OMAStatements.S_mo_55995

/-!
Proof for MO 55995 (finite subgroups of `GL₂(ℂ)`).

1. `g ^ |G| = 1` in the finite group `G`, so `det g ^ |G| = det (g ^ |G|) = 1`; a root of unity
   has norm `1`.
2. Weyl's unitary trick: `H = Sum_{h in G} hᴴ h`. Each summand is positive definite (`h` is
   invertible, so `h.mulVec` is injective), so `H` is positive definite, hence Hermitian with
   `0 < re (star v ⬝ᵥ H v)` for `v ≠ 0`. For `g` in `G`, `gᴴ H g = Sum_h (h g)ᴴ (h g) = H` by
   reindexing the sum with `h ↦ h g`.
-/

namespace OMA.Helpers

open Matrix
open scoped ComplexOrder

theorem mo55995_mulVec_injective (A : GL (Fin 2) ℂ) :
    Function.Injective (A.1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec := by
  intro x y h
  have hx : (A⁻¹.1 * A.1) *ᵥ x = (A⁻¹.1 * A.1) *ᵥ y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]
  have hone : A⁻¹.1 * A.1 = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  simpa [hone] using hx

theorem mo55995_det (G : Subgroup (GL (Fin 2) ℂ)) [Fintype G] (g : G) :
    g.1.1.det ^ Fintype.card G = 1 ∧ ‖g.1.1.det‖ = 1 := by
  have hpow : g ^ Fintype.card G = 1 := pow_card_eq_one
  have h1 : g.1.1.det ^ Fintype.card G = 1 := by
    rw [← Matrix.det_pow, ← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, hpow]
    simp
  refine ⟨h1, ?_⟩
  exact Complex.norm_eq_one_of_pow_eq_one h1 Fintype.card_ne_zero

theorem mo55995_main (G : Subgroup (GL (Fin 2) ℂ)) [Fintype G] :
    (∀ g : G, g.1.1.det ^ Fintype.card G = 1 ∧ ‖g.1.1.det‖ = 1) ∧
    (∃ H : Matrix (Fin 2) (Fin 2) ℂ,
      H.IsHermitian ∧
      (∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ H.mulVec v).re) ∧
      (∀ h : G, h.1.1.conjTranspose * H * h.1.1 = H)) := by
  refine ⟨mo55995_det G, ?_⟩
  set H : Matrix (Fin 2) (Fin 2) ℂ := ∑ h : G, (h.1.1)ᴴ * h.1.1 with hH
  have hpos : H.PosDef := by
    refine Matrix.posDef_sum Finset.univ_nonempty fun h _ => ?_
    exact Matrix.PosDef.conjTranspose_mul_self _ (mo55995_mulVec_injective h.1)
  refine ⟨H, hpos.isHermitian, fun v hv => hpos.re_dotProduct_pos hv, fun g => ?_⟩
  rw [hH, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => ?_)
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul, Units.val_mul, conjTranspose_mul,
    Matrix.mul_assoc]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_55995.main := by
  intro G _
  exact OMA.Helpers.mo55995_main G
