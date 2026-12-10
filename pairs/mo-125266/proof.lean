import OMAStatements.S_mo_125266
import Mathlib

namespace OMA.Helpers.CurvatureTwoDim

open OMA.S_mo_125266

theorem decomp (u : V) : u = u 0 • e 0 + u 1 • e 1 := by
  funext j
  fin_cases j <;> simp [e]

theorem dot_e (x : V) (j : Fin 2) : dotProduct x (e j) = x j := by
  fin_cases j <;> simp [dotProduct, e]

theorem swap10 (C : Curvature) (w : V) : C.R (e 1) (e 0) w = - C.R (e 0) (e 1) w := by
  have h := C.alternate (e 0 + e 1) w
  have h1 := C.linear₁ 1 1 (e 0) (e 1) (e 0 + e 1) w
  have h2 := C.linear₂ 1 1 (e 0) (e 0) (e 1) w
  have h3 := C.linear₂ 1 1 (e 1) (e 0) (e 1) w
  simp only [one_smul] at h1 h2 h3
  rw [h1, h2, h3, C.alternate, C.alternate] at h
  have : C.R (e 0) (e 1) w + C.R (e 1) (e 0) w = 0 := by simpa using h
  exact eq_neg_of_add_eq_zero_right this

theorem R_eq (C : Curvature) (u v w : V) :
    C.R u v w = area u v • C.R (e 0) (e 1) w := by
  have hu := decomp u
  have hv := decomp v
  calc C.R u v w = C.R (u 0 • e 0 + u 1 • e 1) (v 0 • e 0 + v 1 • e 1) w := by
        rw [← hu, ← hv]
    _ = area u v • C.R (e 0) (e 1) w := by
        rw [C.linear₁, C.linear₂, C.linear₂, C.alternate, C.alternate, swap10]
        unfold area
        module

theorem pair_val (C : Curvature) (u v : V) (i j : Fin 2) :
    pairingMatrix C u v i j = C.R u v (e i) j := by
  unfold pairingMatrix
  exact dot_e _ _

theorem skew_val (C : Curvature) (u v : V) (i j : Fin 2) :
    C.R u v (e i) j = - C.R u v (e j) i := by
  have h := C.skew u v (e i) (e j)
  rwa [dot_e, dot_e] at h

theorem key (C : Curvature) (u v : V) :
    C.R u v (e 0) 1 = - (gaussian C * area u v) := by
  rw [skew_val, R_eq]
  simp [gaussian, mul_comm]

end OMA.Helpers.CurvatureTwoDim

open OMA.Helpers.CurvatureTwoDim in
theorem OMA.solution : type_of% @OMA.S_mo_125266.main := by
  intro C u v
  have hT : OMA.S_mo_125266.pairingMatrix C u v =
      (OMA.S_mo_125266.outputMatrix C u v).transpose := by
    ext i j
    simp [pair_val, OMA.S_mo_125266.outputMatrix]
  have hN : OMA.S_mo_125266.pairingMatrix C u v = -OMA.S_mo_125266.outputMatrix C u v := by
    ext i j
    simp only [pair_val, OMA.S_mo_125266.outputMatrix, Matrix.neg_apply]
    exact skew_val C u v i j
  have hpf : OMA.S_mo_125266.pf ((-(2 * Real.pi)⁻¹) • OMA.S_mo_125266.pairingMatrix C u v) =
      OMA.S_mo_125266.gaussian C / (2 * Real.pi) * OMA.S_mo_125266.area u v := by
    simp only [OMA.S_mo_125266.pf, Matrix.smul_apply, smul_eq_mul, pair_val]
    rw [skew_val C u v 1 0, key]
    ring
  refine ⟨hT, hN, hpf, ?_⟩
  have hO : OMA.S_mo_125266.outputMatrix C u v = -OMA.S_mo_125266.pairingMatrix C u v := by
    rw [hN, neg_neg]
  rw [hO, smul_neg, ← hpf]
  simp only [OMA.S_mo_125266.pf, Matrix.neg_apply]
  ring
