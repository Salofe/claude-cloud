import OMAStatements.S_mo_86316

/-! Proof for MO 86316. If `postEval q ∘ T = preEval p`, then `T x = T y` forces equal values.
Conversely, if `preEval p` is constant on the fibres of `T`, define `g y` as the value of
`preEval p` at some preimage of `y` (any default value off the image of `T`); by completeness some
`q` denotes `g`, and `g (T s) = preEval p s` because all preimages give the same value. -/

theorem OMA.solution : type_of% @OMA.S_mo_86316.main := by
  intro α β γ P Q preEval postEval _ complete T p
  classical
  constructor
  · rintro ⟨q, hq⟩ x y hxy
    rw [← hq x, ← hq y, hxy]
  · intro h
    let g : β → γ := fun y => if hy : ∃ x, T x = y then preEval p hy.choose else default
    obtain ⟨q, hq⟩ := complete g
    refine ⟨q, fun s => ?_⟩
    rw [hq]
    have hy : ∃ x, T x = T s := ⟨s, rfl⟩
    simp only [g, dif_pos hy]
    exact h _ _ hy.choose_spec
