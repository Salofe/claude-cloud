import OMAStatements.S_mo_253356
import Mathlib

/-!
Proof idea. Take the quaternion units A = diag(i, -i) and B = [[0,1],[-1,0]]: determinants 1, traces
of A, B, AB are 0. A real conjugate pair X, Y would be traceless with determinant 1 and
anticommute, giving real p,q,r,s,t,u with p^2+qr = s^2+tu = -1 and 2ps+qu+rt = 0; the identity
(tp-qs)^2+t^2+q^2 = t^2(p^2+qr+1)+q^2(s^2+tu+1)-qt(2ps+qu+rt) then forces q = 0, impossible.
-/

namespace OMA.Helpers

open Matrix

/-- `i` as a matrix. -/
def mo253356_A : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
/-- `j` as a matrix. -/
def mo253356_B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

theorem mo253356_real_contra (p q r s t u : ℝ) (h1 : p * p + q * r = -1) (h2 : s * s + t * u = -1)
    (h3 : 2 * p * s + q * u + r * t = 0) : False := by
  have key : (t * p - q * s) ^ 2 + t ^ 2 + q ^ 2 =
      t ^ 2 * (p * p + q * r + 1) + q ^ 2 * (s * s + t * u + 1) - q * t * (2 * p * s + q * u + r * t) := by
    ring
  rw [h1, h2, h3] at key
  have hq : q = 0 := by nlinarith [sq_nonneg (t * p - q * s), sq_nonneg t, sq_nonneg q]
  rw [hq] at h1
  nlinarith [sq_nonneg p]

theorem mo253356_core (g : GL (Fin 2) ℂ)
    (hX : ∀ i j, (((g : Matrix (Fin 2) (Fin 2) ℂ) * mo253356_A *
      ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) i j).im = 0)
    (hY : ∀ i j, (((g : Matrix (Fin 2) (Fin 2) ℂ) * mo253356_B *
      ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) i j).im = 0) : False := by
  set G : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ)
  set Gi : Matrix (Fin 2) (Fin 2) ℂ := ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
  have hGiG : Gi * G = 1 := by simp [G, Gi]
  have hGGi : G * Gi = 1 := by simp [G, Gi]
  set X := G * mo253356_A * Gi with hXdef
  set Y := G * mo253356_B * Gi with hYdef
  have trX : X.trace = 0 := by
    rw [hXdef, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hGiG, Matrix.one_mul]
    simp [mo253356_A, Matrix.trace_fin_two]
  have trY : Y.trace = 0 := by
    rw [hYdef, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hGiG, Matrix.one_mul]
    simp [mo253356_B, Matrix.trace_fin_two]
  have dGG : G.det * Gi.det = 1 := by rw [← Matrix.det_mul, hGGi, Matrix.det_one]
  have detX : X.det = 1 := by
    have hdet : (mo253356_A).det = 1 := by simp [mo253356_A, Matrix.det_fin_two]
    rw [hXdef, Matrix.det_mul, Matrix.det_mul, hdet]
    linear_combination dGG
  have detY : Y.det = 1 := by
    have hdet : (mo253356_B).det = 1 := by simp [mo253356_B, Matrix.det_fin_two]
    rw [hYdef, Matrix.det_mul, Matrix.det_mul, hdet]
    linear_combination dGG
  have hAB : mo253356_A * mo253356_B + mo253356_B * mo253356_A = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mo253356_A, mo253356_B, Matrix.mul_apply]
  have anti : X * Y + Y * X = 0 := by
    have e1 : X * Y = G * (mo253356_A * mo253356_B) * Gi := by
      rw [hXdef, hYdef]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Gi G, hGiG, Matrix.one_mul]
    have e2 : Y * X = G * (mo253356_B * mo253356_A) * Gi := by
      rw [hXdef, hYdef]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Gi G, hGiG, Matrix.one_mul]
    rw [e1, e2, ← Matrix.add_mul, ← Matrix.mul_add, hAB, Matrix.mul_zero, Matrix.zero_mul]
  -- real parts
  have re_eq : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext rfl (by simp [hz])
  rw [Matrix.trace_fin_two] at trX trY
  rw [Matrix.det_fin_two] at detX detY
  have a00 := congrFun (congrFun anti 0) 0
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at a00
  obtain ⟨p, hp⟩ : ∃ p : ℝ, X 0 0 = p := ⟨_, re_eq _ (hX 0 0)⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, X 0 1 = q := ⟨_, re_eq _ (hX 0 1)⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, X 1 0 = r := ⟨_, re_eq _ (hX 1 0)⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, X 1 1 = w := ⟨_, re_eq _ (hX 1 1)⟩
  obtain ⟨s', hs⟩ : ∃ s' : ℝ, Y 0 0 = s' := ⟨_, re_eq _ (hY 0 0)⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, Y 0 1 = t := ⟨_, re_eq _ (hY 0 1)⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, Y 1 0 = u := ⟨_, re_eq _ (hY 1 0)⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, Y 1 1 = z := ⟨_, re_eq _ (hY 1 1)⟩
  rw [hp, hw] at trX
  rw [hs, hz] at trY
  rw [hp, hq, hr, hw] at detX
  rw [hs, ht, hu, hz] at detY
  rw [hp, hq, hr, hs, ht, hu] at a00
  norm_cast at trX trY detX detY a00
  have hw' : w = -p := by linarith
  have hz' : z = -s' := by linarith
  subst hw' hz'
  exact mo253356_real_contra p q r s' t u (by linarith) (by linarith) (by linarith)

theorem mo253356_dets : mo253356_A.det = 1 ∧ mo253356_B.det = 1 ∧ mo253356_A.trace = 0 ∧
    mo253356_B.trace = 0 ∧ (mo253356_A * mo253356_B).trace = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [mo253356_A, mo253356_B, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply]

theorem mo253356_main : type_of% @OMA.S_mo_253356.main := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mo253356_dets
  intro R hR
  refine ⟨mo253356_A, mo253356_B, h1, h2, by rw [h3]; exact R.zero_mem, by rw [h4]; exact R.zero_mem,
    by rw [h5]; exact R.zero_mem, ?_⟩
  rintro ⟨g, hA, hB⟩
  exact mo253356_core g (fun i j => hR _ (hA i j)) (fun i j => hR _ (hB i j))

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_253356.main := OMA.Helpers.mo253356_main
