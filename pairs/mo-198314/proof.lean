import OMAStatements.S_mo_198314

open OMA.S_mo_198314 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_198314.main := by
  intro u v p q hu hv hnn hu1 hv1 hu0 hv0 hp hp1 hq hq1
  have hpq : 0 < p + q := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    have h1 := (hnn y).1
    have h2 := (hnn y).2
    unfold g
    split_ifs
    · have : 0 ≤ 1 - p := by linarith
      positivity
    · have : 0 ≤ 1 - q := by linarith
      positivity
  · intro x
    unfold g
    split_ifs
    · rw [integral_add (hu.const_mul _) (hv.const_mul _), integral_const_mul, integral_const_mul,
        hu1, hv1]
      ring
    · rw [integral_add (hu.const_mul _) (hv.const_mul _), integral_const_mul, integral_const_mul,
        hu1, hv1]
      ring
  · intro x
    have h1 := (hnn x).1
    have h2 := (hnn x).2
    unfold f
    positivity
  · unfold f
    rw [integral_add (hu.const_mul _) (hv.const_mul _), integral_const_mul, integral_const_mul,
      hu1, hv1]
    field_simp
    ring
  · intro y
    have hpt : ∀ x, f u v p q x * g u v p q x y =
        u x * (q / (p + q) * ((1 - p) * u y + p * v y)) +
          v x * (p / (p + q) * (q * u y + (1 - q) * v y)) := by
      intro x
      unfold f g
      by_cases hx : x < 0
      · rw [if_pos hx, hv0 x hx]
        ring
      · rw [if_neg hx, hu0 x (not_lt.mp hx)]
        ring
    simp_rw [hpt]
    rw [integral_add (hu.mul_const _) (hv.mul_const _), integral_mul_const, integral_mul_const,
      hu1, hv1]
    unfold f
    field_simp
    ring
