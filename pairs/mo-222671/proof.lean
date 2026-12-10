import OMAStatements.S_mo_222671
import Mathlib

open OMA.S_mo_222671 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222671.main) := by
  intro H
  let _ : LieRing ℂ := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℂ ℂ := LieAlgebra.ofAssociativeAlgebra
  have hv : secondCohomologyVanishes ℂ ℂ := by
    intro b hb _
    refine ⟨0, fun x y => ?_⟩
    have h1 : b x y = x * y * b 1 1 := by
      have e : b (x • (1 : ℂ)) (y • (1 : ℂ)) = x * y * b 1 1 := by
        rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul]
        ring
      simpa using e
    rw [h1, hb 1, mul_zero, LinearMap.zero_apply]
  have hss := H ℂ ℂ hv
  have _ : IsLieAbelian ℂ := ⟨fun x y => by rw [Ring.lie_def, mul_comm, sub_self]⟩
  have hsub := LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian (R := ℂ) (L := ℂ)
  exact absurd (hsub.elim 0 1) zero_ne_one
