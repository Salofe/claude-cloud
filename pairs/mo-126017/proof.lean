import OMAStatements.S_mo_126017

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_126017.main := by
  intro X _ μ α t c q v acc p dp R hα hq hp hqi hvi hq1 hacc0 hacc b w hR hR2
  have h1α : 1 + α ≠ 0 := by
    intro h
    apply hα
    have : α = -1 := by linarith
    rw [this]; norm_num
  have haccx : ∀ x, acc x = c * q x - ((α - 1) / 2) * (v x ^ 2 / q x) := by
    intro x; have := hacc x; linarith
  have hc : c = -((1 - α) / 2) * ∫ x, v x ^ 2 / q x ∂μ := by
    have hint : (∫ x, acc x ∂μ) = c * (∫ x, q x ∂μ) - ((α - 1) / 2) * ∫ x, v x ^ 2 / q x ∂μ := by
      rw [show (fun x => acc x) = fun x => c * q x - ((α - 1) / 2) * (v x ^ 2 / q x) from
        funext haccx]
      rw [integral_sub (hqi.const_mul c) (hvi.const_mul _), integral_const_mul, integral_const_mul]
    rw [hacc0, hq1] at hint
    linarith
  have hpt : ∀ x, w x * (q x ^ (b - 1) * acc x + (b - 1) * q x ^ (b - 2) * v x ^ 2) =
      c * (w x * q x ^ b) := by
    intro x
    have hqx := hq x
    have e1 : q x ^ (b - 1) = q x ^ b / q x := Real.rpow_sub_one hqx.ne' b
    have e2 : q x ^ (b - 2) = q x ^ b / q x ^ 2 := by
      rw [Real.rpow_sub hqx, Real.rpow_two]
    rw [haccx x, e1, e2]
    simp only [b]
    field_simp
    ring
  rw [hR2]
  simp_rw [hpt]
  rw [integral_const_mul]
  have hW : (∫ x, w x * q x ^ b ∂μ) = -((1 + α) / 4) * R t := by
    rw [hR]; field_simp
  rw [hW, hc]
  field_simp
  ring
