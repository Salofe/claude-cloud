import OMAStatements.S_mo_327534

open OMA.S_mo_327534

theorem OMA.solution : type_of% @OMA.S_mo_327534.main := by
  intro x y hx0 hx1 hy hS
  have hSpos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hTpos : 0 < (1 - x) ^ 2 + y ^ 2 := by positivity
  have h1x : 0 < 1 - x := by linarith
  have hSx : 0 < x ^ 2 + y ^ 2 - x := by linarith
  have hT1 : 1 - x < (1 - x) ^ 2 + y ^ 2 := by nlinarith
  have hSne : x ^ 2 + y ^ 2 ≠ 0 := hSpos.ne'
  have hTne : (1 - x) ^ 2 + y ^ 2 ≠ 0 := hTpos.ne'
  have hxne : x ≠ 0 := hx0.ne'
  have h1xne : 1 - x ≠ 0 := h1x.ne'
  have hSxne : x ^ 2 + y ^ 2 - x ≠ 0 := hSx.ne'
  have hSxne' : -x + x ^ 2 + y ^ 2 ≠ 0 := by intro h; apply hSxne; linarith
  have hSxne'' : x ^ 2 - x + y ^ 2 ≠ 0 := by intro h; apply hSxne; linarith
  refine ⟨x, x / (x ^ 2 + y ^ 2), (1 - x) / ((1 - x) ^ 2 + y ^ 2), hx0, hx1, by positivity,
    (div_lt_one hSpos).2 hS, by positivity, (div_lt_one hTpos).2 hT1, ?_⟩
  have hk1 : 0 < ((1 - x) ^ 2 + y ^ 2) / (1 - x) := by positivity
  have hk2 : 0 < (x ^ 2 + y ^ 2) / x := by positivity
  have hk3 : 0 < (x ^ 2 + y ^ 2) * ((1 - x) ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2 - x) := by positivity
  refine ⟨(((1 - x) ^ 2 + y ^ 2) / (1 - x) * (x - (1 + (1 - x) / ((1 - x) ^ 2 + y ^ 2) * (x - 1))),
      ((1 - x) ^ 2 + y ^ 2) / (1 - x) * (0 - (1 - x) / ((1 - x) ^ 2 + y ^ 2) * y)),
    ((x ^ 2 + y ^ 2) / x * (x / (x ^ 2 + y ^ 2) * x - x),
      (x ^ 2 + y ^ 2) / x * (x / (x ^ 2 + y ^ 2) * y - 0)),
    ((x ^ 2 + y ^ 2) * ((1 - x) ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2 - x) *
        ((1 + (1 - x) / ((1 - x) ^ 2 + y ^ 2) * (x - 1)) - x / (x ^ 2 + y ^ 2) * x),
      (x ^ 2 + y ^ 2) * ((1 - x) ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2 - x) *
        ((1 - x) / ((1 - x) ^ 2 + y ^ 2) * y - x / (x ^ 2 + y ^ 2) * y)),
    1 / (((1 - x) ^ 2 + y ^ 2) / (1 - x)), 1 / ((x ^ 2 + y ^ 2) / x),
    1 / ((x ^ 2 + y ^ 2) * ((1 - x) ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2 - x)),
    by positivity, by positivity, by positivity, ?_⟩
  simp only [travel, bounce]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    (field_simp; try ring)
