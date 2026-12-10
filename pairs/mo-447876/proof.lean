import OMAStatements.S_mo_447876

namespace OMA.Helpers
open OMA.S_mo_447876

abbrev Z4 := ℤ × ℤ × ℤ × ℤ

theorem th447876_reindex (z τ z' τ' : ℂ) (σ : Z4 ≃ Z4)
    (h : ∀ k, summand z' τ' k = summand z τ (σ k)) : theta z' τ' = theta z τ := by
  unfold theta
  simp_rw [h]
  exact Equiv.tsum_eq σ (summand z τ)

def th447876_swap : Z4 ≃ Z4 where
  toFun k := (k.1, k.2.2.1, k.2.1, k.2.2.2)
  invFun k := (k.1, k.2.2.1, k.2.1, k.2.2.2)
  left_inv k := rfl
  right_inv k := rfl

def th447876_negz : Z4 ≃ Z4 where
  toFun k := (-k.1, -k.2.1, k.2.2.1, k.2.2.2)
  invFun k := (-k.1, -k.2.1, k.2.2.1, k.2.2.2)
  left_inv k := by simp
  right_inv k := by simp

def th447876_negt : Z4 ≃ Z4 where
  toFun k := (-k.1, k.2.1, -k.2.2.1, k.2.2.2)
  invFun k := (-k.1, k.2.1, -k.2.2.1, k.2.2.2)
  left_inv k := by simp
  right_inv k := by simp

def th447876_shz : Z4 ≃ Z4 where
  toFun k := (k.1, k.2.1, k.2.2.1 + k.1, k.2.2.2 + k.2.1)
  invFun k := (k.1, k.2.1, k.2.2.1 - k.1, k.2.2.2 - k.2.1)
  left_inv k := by simp
  right_inv k := by simp

def th447876_sht : Z4 ≃ Z4 where
  toFun k := (k.1, k.2.1 + k.1, k.2.2.1, k.2.2.2 + k.2.2.1)
  invFun k := (k.1, k.2.1 - k.1, k.2.2.1, k.2.2.2 - k.2.2.1)
  left_inv k := by simp
  right_inv k := by simp

def th447876_invz : Z4 ≃ Z4 where
  toFun k := (k.2.2.1, k.2.2.2, -k.1, -k.2.1)
  invFun k := (-k.2.2.1, -k.2.2.2, k.1, k.2.1)
  left_inv k := by simp
  right_inv k := by simp

def th447876_invt : Z4 ≃ Z4 where
  toFun k := (k.2.1, -k.1, k.2.2.2, -k.2.2.1)
  invFun k := (-k.2.1, k.1, -k.2.2.2, k.2.2.1)
  left_inv k := by simp
  right_inv k := by simp

theorem th447876_swap_eq (z τ : ℂ) (k : Z4) :
    summand τ z k = summand z τ (th447876_swap k) := by
  obtain ⟨a, b, c, d⟩ := k
  simp only [summand, th447876_swap, Equiv.coe_fn_mk]
  have e1 : Complex.normSq ((a * z + b) * τ + (c * z + d)) =
      Complex.normSq ((a * τ + c) * z + (b * τ + d)) := by ring_nf
  have e2 : Complex.normSq ((a * z + b) * (starRingEnd ℂ) τ + (c * z + d)) =
      Complex.normSq ((a * τ + c) * (starRingEnd ℂ) z + (b * τ + d)) := by
    rw [← Complex.normSq_conj]
    congr 1
    simp only [map_add, map_mul, Complex.conj_conj, map_intCast]
    ring
  rw [e1, e2, mul_comm τ.im]

theorem th447876_negz_eq (z τ : ℂ) (k : Z4) :
    summand (-(starRingEnd ℂ) z) τ k = summand z τ (th447876_negz k) := by
  obtain ⟨a, b, c, d⟩ := k
  simp only [summand, th447876_negz, Equiv.coe_fn_mk, map_neg, Complex.conj_conj, Complex.neg_im,
    Complex.conj_im, neg_neg, Int.cast_neg]
  have e1 : Complex.normSq ((a * τ + b) * -(starRingEnd ℂ) z + (c * τ + d)) =
      Complex.normSq ((-a * τ + -b) * (starRingEnd ℂ) z + (c * τ + d)) := by ring_nf
  have e2 : Complex.normSq ((a * τ + b) * -z + (c * τ + d)) =
      Complex.normSq ((-a * τ + -b) * z + (c * τ + d)) := by ring_nf
  rw [e1, e2, add_comm (Complex.normSq ((-a * τ + -b) * (starRingEnd ℂ) z + (c * τ + d)))]

theorem th447876_negt_eq (z τ : ℂ) (k : Z4) :
    summand z (-(starRingEnd ℂ) τ) k = summand z τ (th447876_negt k) := by
  obtain ⟨a, b, c, d⟩ := k
  simp only [summand, th447876_negt, Equiv.coe_fn_mk, Complex.neg_im, Complex.conj_im, neg_neg,
    Int.cast_neg]
  have e1 : Complex.normSq ((a * -(starRingEnd ℂ) τ + b) * z + (c * -(starRingEnd ℂ) τ + d)) =
      Complex.normSq ((-a * τ + b) * (starRingEnd ℂ) z + (-c * τ + d)) := by
    rw [← Complex.normSq_conj]
    congr 1
    simp only [map_add, map_mul, map_neg, Complex.conj_conj, map_intCast]
    ring
  have e2 : Complex.normSq ((a * -(starRingEnd ℂ) τ + b) * (starRingEnd ℂ) z +
      (c * -(starRingEnd ℂ) τ + d)) = Complex.normSq ((-a * τ + b) * z + (-c * τ + d)) := by
    rw [← Complex.normSq_conj]
    congr 1
    simp only [map_add, map_mul, map_neg, Complex.conj_conj, map_intCast]
    ring
  rw [e1, e2, add_comm (Complex.normSq ((-a * τ + b) * (starRingEnd ℂ) z + (-c * τ + d)))]

theorem th447876_shz_eq (z τ : ℂ) (k : Z4) :
    summand (z + 1) τ k = summand z τ (th447876_shz k) := by
  obtain ⟨a, b, c, d⟩ := k
  simp only [summand, th447876_shz, Equiv.coe_fn_mk, map_add, map_one, Complex.add_im,
    Complex.one_im, add_zero, Int.cast_add]
  congr 5 <;> ring_nf

theorem th447876_sht_eq (z τ : ℂ) (k : Z4) :
    summand z (τ + 1) k = summand z τ (th447876_sht k) := by
  obtain ⟨a, b, c, d⟩ := k
  simp only [summand, th447876_sht, Equiv.coe_fn_mk, Complex.add_im, Complex.one_im, add_zero,
    Int.cast_add]
  congr 5 <;> ring_nf

theorem th447876_invz_eq (z τ : ℂ) (hz : 0 < z.im) (k : Z4) :
    summand (-z⁻¹) τ k = summand z τ (th447876_invz k) := by
  obtain ⟨a, b, c, d⟩ := k
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hN : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  have hzc : (starRingEnd ℂ) z ≠ 0 := (map_ne_zero _).mpr hz0
  simp only [summand, th447876_invz, Equiv.coe_fn_mk, Int.cast_neg]
  have e1 : ((a : ℂ) * τ + b) * -z⁻¹ + (c * τ + d) =
      ((c * τ + d) * z + (-a * τ + -b)) / z := by
    field_simp
    ring
  have e2 : ((a : ℂ) * τ + b) * (starRingEnd ℂ) (-z⁻¹) + (c * τ + d) =
      ((c * τ + d) * (starRingEnd ℂ) z + (-a * τ + -b)) / (starRingEnd ℂ) z := by
    rw [map_neg, map_inv₀]
    field_simp
    ring
  have him : (-z⁻¹).im = z.im / Complex.normSq z := by
    simp [Complex.inv_im, neg_div]
  rw [e1, e2, Complex.normSq_div, Complex.normSq_div, Complex.normSq_conj, him]
  congr 2
  field_simp

theorem th447876_invt_eq (z τ : ℂ) (ht : 0 < τ.im) (k : Z4) :
    summand z (-τ⁻¹) k = summand z τ (th447876_invt k) := by
  obtain ⟨a, b, c, d⟩ := k
  have ht0 : τ ≠ 0 := fun h => by rw [h] at ht; simp at ht
  have hN : 0 < Complex.normSq τ := Complex.normSq_pos.mpr ht0
  simp only [summand, th447876_invt, Equiv.coe_fn_mk, Int.cast_neg]
  have e1 : ((a : ℂ) * -τ⁻¹ + b) * z + (c * -τ⁻¹ + d) =
      ((b * τ + -a) * z + (d * τ + -c)) / τ := by
    field_simp
    ring
  have e2 : ((a : ℂ) * -τ⁻¹ + b) * (starRingEnd ℂ) z + (c * -τ⁻¹ + d) =
      ((b * τ + -a) * (starRingEnd ℂ) z + (d * τ + -c)) / τ := by
    field_simp
    ring
  have him : (-τ⁻¹).im = τ.im / Complex.normSq τ := by
    simp [Complex.inv_im, neg_div]
  rw [e1, e2, Complex.normSq_div, Complex.normSq_div, him]
  congr 2
  field_simp

end OMA.Helpers

open OMA.S_mo_447876 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_447876.main := by
  intro z τ hz ht
  refine ⟨(th447876_reindex z τ τ z th447876_swap (th447876_swap_eq z τ)).symm,
    th447876_reindex z τ _ _ th447876_negz (th447876_negz_eq z τ),
    th447876_reindex z τ _ _ th447876_negt (th447876_negt_eq z τ),
    th447876_reindex z τ _ _ th447876_shz (th447876_shz_eq z τ),
    th447876_reindex z τ _ _ th447876_sht (th447876_sht_eq z τ),
    th447876_reindex z τ _ _ th447876_invz (th447876_invz_eq z τ hz),
    th447876_reindex z τ _ _ th447876_invt (th447876_invt_eq z τ ht)⟩
