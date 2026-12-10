import OMAStatements.S_mo_401917

namespace OMA.Helpers
open OMA.S_mo_401917

theorem symb401917_scale_pos {n : ℕ} (φ Φ : Phase n → ℝ) (hφ : ∀ X, 0 < φ X)
    (hΦ : ∀ X, 0 < Φ X) (X : Phase n) (i : Fin n ⊕ Fin n) : 0 < scale φ Φ X i := by
  cases i with
  | inl j => exact hφ X
  | inr j => exact hΦ X

theorem symb401917_coord_le {n : ℕ} (φ Φ : Phase n → ℝ) (X T : Phase n)
    (i : Fin n ⊕ Fin n) : |T i / scale φ Φ X i| ≤ metricNorm φ Φ X T := by
  unfold metricNorm
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun j => (T j / scale φ Φ X j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem symb401917_single {n : ℕ} (φ Φ : Phase n → ℝ) (hφ : ∀ X, 0 < φ X)
    (hΦ : ∀ X, 0 < Φ X) (X : Phase n) (i : Fin n ⊕ Fin n) :
    metricNorm φ Φ X (Pi.single i 1) = 1 / scale φ Φ X i := by
  have hs := symb401917_scale_pos φ Φ hφ hΦ X i
  unfold metricNorm
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  rw [Pi.single_eq_same, Real.sqrt_sq (by positivity)]

end OMA.Helpers

open OMA.S_mo_401917 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_401917.main := by
  intro n a M φ Φ _ hM hφ hΦ
  constructor
  · intro h
    choose C hC0 hC using h
    refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i, fun X T => ?_⟩
    have hT : T = ∑ i, T i • (Pi.single i (1 : ℝ) : Phase n) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have key : ∀ i, ‖T i • fderiv ℝ a X (Pi.single i 1)‖ ≤ C i * M X * metricNorm φ Φ X T := by
      intro i
      have hs := symb401917_scale_pos φ Φ hφ hΦ X i
      have hc := symb401917_coord_le φ Φ X T i
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := hC i X
      rw [abs_div, abs_of_pos hs] at hc
      have hMX := hM X
      calc |T i| * ‖fderiv ℝ a X (Pi.single i 1)‖ ≤ |T i| * (C i * M X / scale φ Φ X i) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = C i * M X * (|T i| / scale φ Φ X i) := by ring
        _ ≤ C i * M X * metricNorm φ Φ X T :=
            mul_le_mul_of_nonneg_left hc (by have := hC0 i; positivity)
    calc ‖fderiv ℝ a X T‖ = ‖∑ i, T i • fderiv ℝ a X (Pi.single i 1)‖ := by
          conv_lhs => rw [hT]
          rw [map_sum]
          simp only [map_smul]
      _ ≤ ∑ i, ‖T i • fderiv ℝ a X (Pi.single i 1)‖ := norm_sum_le _ _
      _ ≤ ∑ i, C i * M X * metricNorm φ Φ X T := Finset.sum_le_sum fun i _ => key i
      _ = (∑ i, C i) * M X * metricNorm φ Φ X T := by rw [Finset.sum_mul, Finset.sum_mul]
  · rintro ⟨C, hC0, hC⟩ i
    refine ⟨C, hC0, fun X => ?_⟩
    have h := hC X (Pi.single i 1)
    rw [symb401917_single φ Φ hφ hΦ X i] at h
    calc ‖fderiv ℝ a X (Pi.single i 1)‖ ≤ C * M X * (1 / scale φ Φ X i) := h
      _ = C * M X / scale φ Φ X i := by ring
