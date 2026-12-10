import OMAStatements.S_mo_473010
import Mathlib

/-! The contraction of `(f ⊗ id)(Σ bᵢ ⊗ bᵢ*)` is `Σ bᵢ*(f bᵢ)`, the matrix trace of `f`, hence
`LinearMap.trace f`. The four clauses follow from trace identities. -/

namespace OMA.Helpers

open TensorProduct OMA.S_mo_473010

theorem contr473010_trace {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) (f : V →ₗ[k] V) :
    contraction b f = LinearMap.trace k V f := by
  classical
  have : FiniteDimensional k V := Module.Finite.of_basis b
  rw [LinearMap.trace_eq_matrix_trace k b f, Matrix.trace]
  simp [contraction, map_sum, LinearMap.toMatrix_apply]

end OMA.Helpers

open OMA.Helpers OMA.S_mo_473010 in
theorem OMA.solution : type_of% @OMA.S_mo_473010.main := by
  intro k V _ _ _ G W _ _ _ _ _ _ ι κ _ _ b c ρ
  refine ⟨fun g => ?_, ?_, fun f h => ?_, fun a => ?_⟩
  · rw [contr473010_trace]; rfl
  · rw [contr473010_trace, map_one]; exact LinearMap.trace_one k V
  · rw [contr473010_trace, contr473010_trace, contr473010_trace]
    exact LinearMap.trace_tensorProduct' f h
  · rw [contr473010_trace]; simp
