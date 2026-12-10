import OMAStatements.S_arxiv_2302_10044
import Mathlib

open OMA.S_arxiv_2302_10044 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10044.main := by
  intro G _ _ x
  simp only [characterIdempotent, Finset.smul_sum, MonoidAlgebra.smul_single, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h := map_sum (MonoidAlgebra.singleAddHom (R := ℂ) g⁻¹)
    (fun χ : MulChar G ℂ => x χ * ((Fintype.card G : ℂ)⁻¹ * χ g)) Finset.univ
  simp only [MonoidAlgebra.singleAddHom_apply] at h
  rw [← h, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun χ _ => ?_
  ring
