import OMAStatements.S_mo_301548
import Mathlib

/-!
Proof for mo-301548. Write p = u + v i and N = u^2 + uv - a v^2 for its norm. In the
algebra with parameters (a, 1, b) the elements i and p j satisfy the relations of the
algebra with parameters (a, 1, b N), since conjugation by j sends p to its conjugate.
Symmetrically i and p^(-1) j give the relations of (a, 1, b) inside the other algebra.
The two lifted algebra maps are mutually inverse, checked on i and j.
-/

namespace OMA.Helpers
open scoped Quaternion
open QuaternionAlgebra

/-- The basis of the target algebra with second generator (u + v i) j. -/
def fwd301548 {K : Type*} [Field K] (a b u v : K) :
    QuaternionAlgebra.Basis ℍ[K,a,1,b] a 1 (b * (u ^ 2 + u * v - a * v ^ 2)) where
  i := ⟨0, 1, 0, 0⟩
  j := ⟨u, v, 0, 0⟩ * ⟨0, 0, 1, 0⟩
  k := ⟨0, 1, 0, 0⟩ * (⟨u, v, 0, 0⟩ * ⟨0, 0, 1, 0⟩)
  i_mul_i := by ext <;> simp
  j_mul_j := by ext <;> simp <;> ring
  i_mul_j := rfl
  j_mul_i := by ext <;> simp <;> ring

/-- The basis of the source algebra with second generator (u + v i)^(-1) j. -/
noncomputable def bwd301548 {K : Type*} [Field K] (a b u v : K)
    (hN : u ^ 2 + u * v - a * v ^ 2 ≠ 0) :
    QuaternionAlgebra.Basis ℍ[K,a,1,b * (u ^ 2 + u * v - a * v ^ 2)] a 1 b where
  i := ⟨0, 1, 0, 0⟩
  j := ⟨(u + v) / (u ^ 2 + u * v - a * v ^ 2), -v / (u ^ 2 + u * v - a * v ^ 2), 0, 0⟩ *
    ⟨0, 0, 1, 0⟩
  k := ⟨0, 1, 0, 0⟩ * (⟨(u + v) / (u ^ 2 + u * v - a * v ^ 2),
    -v / (u ^ 2 + u * v - a * v ^ 2), 0, 0⟩ * ⟨0, 0, 1, 0⟩)
  i_mul_i := by ext <;> simp
  j_mul_j := by
    have hN' : u * v + u ^ 2 - v ^ 2 * a ≠ 0 := by intro h; apply hN; linear_combination h
    ext <;> simp <;> first | ring1 | linear_combination b * ((u * v + u ^ 2 - v ^ 2 * a) * (u * v + u ^ 2 - v ^ 2 * a)⁻¹ + 1) * mul_inv_cancel₀ hN' | linear_combination b * mul_inv_cancel₀ hN'
  i_mul_j := rfl
  j_mul_i := by ext <;> simp <;> ring

end OMA.Helpers

open OMA.Helpers QuaternionAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_301548.main := by
  intro K _ _ a b u v hb N hN
  have hN' : u * v + u ^ 2 - v ^ 2 * a ≠ 0 := by
    intro h; apply hN; show u ^ 2 + u * v - a * v ^ 2 = 0; linear_combination h
  refine ⟨AlgEquiv.ofAlgHom (fwd301548 a b u v).liftHom (bwd301548 a b u v hN).liftHom ?_ ?_⟩
  · ext <;> simp [fwd301548, bwd301548, Basis.lift] <;> first | ring1 | linear_combination mul_inv_cancel₀ hN'
  · ext <;> simp [fwd301548, bwd301548, Basis.lift] <;> first | ring1 | linear_combination mul_inv_cancel₀ hN'
