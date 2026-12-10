import OMAStatements.S_mo_125266
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_125266

theorem mo125266_dot (x : V) (j : Fin 2) : dotProduct x (e j) = x j := by
  fin_cases j <;> simp [dotProduct, e, Fin.sum_univ_two]

theorem mo125266_decomp (u : V) : u = u 0 • e 0 + u 1 • e 1 := by
  funext j
  fin_cases j <;> simp [e]

theorem mo125266_anti (C : Curvature) (w : V) : C.R (e 1) (e 0) w = -C.R (e 0) (e 1) w := by
  have h := C.alternate ((1 : ℝ) • e 0 + (1 : ℝ) • e 1) w
  rw [C.linear₁, C.linear₂, C.linear₂, C.alternate, C.alternate] at h
  simp only [one_smul, smul_zero, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem mo125266_key (C : Curvature) (u v w : V) :
    C.R u v w = area u v • C.R (e 0) (e 1) w := by
  conv_lhs => rw [mo125266_decomp u, mo125266_decomp v]
  rw [C.linear₁, C.linear₂, C.linear₂, C.alternate, C.alternate,
    mo125266_anti]
  unfold area
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
  ring

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_125266.main := by
  intro C u v
  have skew' : ∀ i j : Fin 2, OMA.S_mo_125266.pairingMatrix C u v i j =
      -OMA.S_mo_125266.outputMatrix C u v i j := by
    intro i j
    unfold OMA.S_mo_125266.pairingMatrix OMA.S_mo_125266.outputMatrix
    rw [C.skew, mo125266_dot]
  have tr : ∀ i j : Fin 2, OMA.S_mo_125266.pairingMatrix C u v i j =
      OMA.S_mo_125266.outputMatrix C u v j i := by
    intro i j
    unfold OMA.S_mo_125266.pairingMatrix OMA.S_mo_125266.outputMatrix
    rw [mo125266_dot]
  have h1 : (C.R u v (OMA.S_mo_125266.e 1)) 0 =
      OMA.S_mo_125266.area u v * OMA.S_mo_125266.gaussian C := by
    rw [mo125266_key]
    rfl
  have h2 : (C.R u v (OMA.S_mo_125266.e 0)) 1 =
      -(OMA.S_mo_125266.area u v * OMA.S_mo_125266.gaussian C) := by
    have := C.skew u v (OMA.S_mo_125266.e 0) (OMA.S_mo_125266.e 1)
    rw [mo125266_dot, mo125266_dot] at this
    rw [this, h1]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    rw [tr, Matrix.transpose_apply]
  · ext i j
    rw [skew', Matrix.neg_apply]
  · unfold OMA.S_mo_125266.pf
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [tr, tr]
    unfold OMA.S_mo_125266.outputMatrix
    rw [h1, h2]
    field_simp
    ring
  · unfold OMA.S_mo_125266.pf
    simp only [Matrix.smul_apply, smul_eq_mul]
    unfold OMA.S_mo_125266.outputMatrix
    rw [h1, h2]
    field_simp
    ring
