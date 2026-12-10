import OMAStatements.S_mo_253356
import Mathlib

open Matrix

namespace OMA.Helpers

theorem mo253356_real (a b c d e f g h : ℝ)
    (x1 : a * a + b * c = -1) (x2 : a * b + b * d = 0) (x3 : c * a + d * c = 0)
    (x4 : c * b + d * d = -1)
    (y1 : e * e + f * g = -1) (y2 : e * f + f * h = 0) (y3 : g * e + h * g = 0)
    (y4 : g * f + h * h = -1)
    (z1 : a * e + b * g + (e * a + f * c) = 0) : False := by
  have hd : d = -a := by
    by_contra hne
    have hs : a + d ≠ 0 := fun h0 => hne (by linarith)
    have hb : b = 0 := by
      have : b * (a + d) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact h0
      · exact absurd h0 hs
    rw [hb] at x1
    nlinarith [sq_nonneg a]
  have hh : h = -e := by
    by_contra hne
    have hs : e + h ≠ 0 := fun h0 => hne (by linarith)
    have hf : f = 0 := by
      have : f * (e + h) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact h0
      · exact absurd h0 hs
    rw [hf] at y1
    nlinarith [sq_nonneg e]
  have h1 : a ^ 2 + b * c + 1 = 0 := by linarith
  have h2 : e ^ 2 + f * g + 1 = 0 := by linarith
  have h3 : 2 * a * e + b * g + c * f = 0 := by linarith
  have key : (1 + a ^ 2 + ((b + c) / 2) ^ 2) * (1 + e ^ 2 + ((f + g) / 2) ^ 2) -
      (a * e + ((b + c) / 2) * ((f + g) / 2)) ^ 2 = 0 := by
    linear_combination ((b - c) / 2) ^ 2 * h2 + ((f - g) / 2) ^ 2 * h1 +
      (a ^ 2 + b * c + 1) * h2 - ((b - c) / 2) * ((f - g) / 2) * h3 -
      (2 * a * e + b * g + c * f) / 4 * h3
  nlinarith [sq_nonneg (a * ((f + g) / 2) - ((b + c) / 2) * e), sq_nonneg a, sq_nonneg e,
    sq_nonneg ((b + c) / 2), sq_nonneg ((f + g) / 2)]

/-- The quaternion pair. -/
noncomputable def mo253356_A : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
def mo253356_B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

theorem mo253356_AA : mo253356_A * mo253356_A = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mo253356_A, Matrix.mul_apply, Fin.sum_univ_two]

theorem mo253356_BB : mo253356_B * mo253356_B = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mo253356_B, Matrix.mul_apply, Fin.sum_univ_two]

theorem mo253356_AB : mo253356_A * mo253356_B = -(mo253356_B * mo253356_A) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mo253356_A, mo253356_B, Matrix.mul_apply, Fin.sum_univ_two]

theorem mo253356_conj (P Q M N : Matrix (Fin 2) (Fin 2) ℂ) (hQP : Q * P = 1) :
    (P * M * Q) * (P * N * Q) = P * (M * N) * Q := by
  calc (P * M * Q) * (P * N * Q) = P * M * (Q * P) * N * Q := by simp only [mul_assoc]
    _ = P * (M * N) * Q := by rw [hQP, mul_one]; simp only [mul_assoc]

theorem mo253356_noreal (X Y : Matrix (Fin 2) (Fin 2) ℂ) (hX : ∀ i j, (X i j).im = 0)
    (hY : ∀ i j, (Y i j).im = 0) (hXX : X * X = -1) (hYY : Y * Y = -1)
    (hXY : X * Y + Y * X = 0) : False := by
  have rX : ∀ i j, X i j = ((X i j).re : ℂ) := fun i j => Complex.ext (by simp) (by simp [hX i j])
  have rY : ∀ i j, Y i j = ((Y i j).re : ℂ) := fun i j => Complex.ext (by simp) (by simp [hY i j])
  have eX := fun i j => congrFun (congrFun hXX i) j
  have eY := fun i j => congrFun (congrFun hYY i) j
  have eZ := fun i j => congrFun (congrFun hXY i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.neg_apply,
    Matrix.one_apply, Matrix.zero_apply] at eX eY eZ
  have x1 := eX 0 0
  have x2 := eX 0 1
  have x3 := eX 1 0
  have x4 := eX 1 1
  have y1 := eY 0 0
  have y2 := eY 0 1
  have y3 := eY 1 0
  have y4 := eY 1 1
  have z1 := eZ 0 0
  simp only [Fin.isValue, if_true, if_false, zero_ne_one, one_ne_zero, neg_zero] at x1 x2 x3 x4 y1 y2 y3 y4 z1
  obtain ⟨a, ha⟩ : ∃ r : ℝ, X 0 0 = r := ⟨_, rX 0 0⟩
  obtain ⟨b, hb⟩ : ∃ r : ℝ, X 0 1 = r := ⟨_, rX 0 1⟩
  obtain ⟨c, hc⟩ : ∃ r : ℝ, X 1 0 = r := ⟨_, rX 1 0⟩
  obtain ⟨d, hd⟩ : ∃ r : ℝ, X 1 1 = r := ⟨_, rX 1 1⟩
  obtain ⟨e, he⟩ : ∃ r : ℝ, Y 0 0 = r := ⟨_, rY 0 0⟩
  obtain ⟨f, hf⟩ : ∃ r : ℝ, Y 0 1 = r := ⟨_, rY 0 1⟩
  obtain ⟨g, hg⟩ : ∃ r : ℝ, Y 1 0 = r := ⟨_, rY 1 0⟩
  obtain ⟨h, hh⟩ : ∃ r : ℝ, Y 1 1 = r := ⟨_, rY 1 1⟩
  simp only [ha, hb, hc, hd, he, hf, hg, hh] at x1 x2 x3 x4 y1 y2 y3 y4 z1
  exact mo253356_real a b c d e f g h (by exact_mod_cast x1) (by exact_mod_cast x2)
    (by exact_mod_cast x3) (by exact_mod_cast x4) (by exact_mod_cast y1) (by exact_mod_cast y2)
    (by exact_mod_cast y3) (by exact_mod_cast y4) (by exact_mod_cast z1)

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_253356.main := by
  intro R hR
  refine ⟨mo253356_A, mo253356_B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mo253356_A, Matrix.det_fin_two]
  · simp [mo253356_B, Matrix.det_fin_two]
  · have : mo253356_A.trace = 0 := by simp [mo253356_A, Matrix.trace_fin_two]
    rw [this]; exact R.zero_mem
  · have : mo253356_B.trace = 0 := by simp [mo253356_B, Matrix.trace_fin_two]
    rw [this]; exact R.zero_mem
  · have : (mo253356_A * mo253356_B).trace = 0 := by
      simp [mo253356_A, mo253356_B, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this]; exact R.zero_mem
  · rintro ⟨P, hA, hB⟩
    have hQP : ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * (P : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hPQ : (P : Matrix (Fin 2) (Fin 2) ℂ) * ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    apply mo253356_noreal _ _ (fun i j => hR _ (hA i j)) (fun i j => hR _ (hB i j))
    · rw [mo253356_conj _ _ _ _ hQP, mo253356_AA, mul_neg, mul_one, neg_mul, hPQ]
    · rw [mo253356_conj _ _ _ _ hQP, mo253356_BB, mul_neg, mul_one, neg_mul, hPQ]
    · rw [mo253356_conj _ _ _ _ hQP, mo253356_conj _ _ _ _ hQP, mo253356_AB, mul_neg, neg_mul,
        neg_add_cancel]
