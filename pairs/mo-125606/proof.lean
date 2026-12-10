import OMAStatements.S_mo_125606

open OMA.S_mo_125606

namespace OMA.Helpers

theorem bschur125606_minor {n : ℕ} (a b : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    (B a b).submatrix Fin.succ j.succAbove = B (a ∘ Fin.succ) (b ∘ j.succAbove) := rfl

theorem bschur125606_det_zero : ∀ (n : ℕ) (a b : Fin n → ℕ), StrictMono a → StrictMono b →
    (∃ i, a i < b i) → (B a b).det = 0 := by
  intro n
  induction n with
  | zero => intro a b _ _ h; obtain ⟨i, _⟩ := h; exact i.elim0
  | succ m ih =>
    intro a b ha hb h
    obtain ⟨i, hi⟩ := h
    rw [Matrix.det_succ_row_zero]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : i ≤ j
    · have h0 : a 0 < b j := lt_of_le_of_lt (ha.monotone (Fin.zero_le i))
        (lt_of_lt_of_le hi (hb.monotone hij))
      simp [B, Nat.choose_eq_zero_of_lt h0]
    · push_neg at hij
      cases i using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ k =>
        have hjk : j ≤ k.castSucc := Fin.le_castSucc_iff.2 hij
        rw [bschur125606_minor]
        rw [ih (a ∘ Fin.succ) (b ∘ j.succAbove) (ha.comp (Fin.strictMono_succ))
          (hb.comp (Fin.strictMono_succAbove j)) ⟨k, ?_⟩, mul_zero]
        simp only [Function.comp]
        rw [Fin.succAbove_of_le_castSucc j k hjk]
        exact hi

theorem bschur125606_V_ne {n : ℕ} (a : Fin n → ℕ) (ha : StrictMono a) : V a ≠ 0 := by
  unfold V
  rw [Matrix.det_vandermonde_ne_zero_iff]
  intro x y h
  exact ha.injective (Nat.cast_injective h)

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_125606.main := by
  refine ⟨fun n a b ha hb => ⟨fun h => ?_, ?_⟩, fun n a b ha hb => ?_⟩
  · unfold binomSchur
    rw [OMA.Helpers.bschur125606_det_zero n a b ha hb h, zero_div]
  · unfold binomSchur shifted
    have hB : B a b = Matrix.of fun i j => (fun j => ((b j).factorial : ℚ)⁻¹) j *
        (Matrix.of fun i j => ((a i).descFactorial (b j) : ℚ)) i j := by
      ext i j
      simp only [B, Matrix.of_apply]
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      field_simp
    rw [hB, Matrix.det_mul_row, Finset.prod_inv_distrib]
    ring
  · unfold binomSchur
    have hV' := OMA.Helpers.bschur125606_V_ne (a ∘ Fin.succ) (ha.comp Fin.strictMono_succ)
    rw [Matrix.det_succ_row_zero, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [OMA.Helpers.bschur125606_minor]
    simp only [B, Matrix.of_apply]
    field_simp
