import OMAStatements.S_mo_50922

/-!
Proof of the classification of rational points of x^2 y^2 + 1 = (x^2 + y^2) b^2 by the conic pencil.

Key facts: v is in roots w exactly when v^2 = w (Rat.sqrt (v * v) = |v|). For b nonzero, a point
(C, D) of the conic D^2 - b^4 C^2 = 1 - b^4 lifts to (x, y) exactly when x^2 = b^2 + D - b^2 C and
y^2 = b^2 - D - b^2 C; these two equations reproduce the surface equation (using the conic) and the
projection. For b^4 different from 1, a surface point projects to a conic point with
t = D - b^2 C nonzero (else 1 - b^4 = 0), and D + b^2 C = (1 - b^4)/t, so the point is lineParam b t.
-/

namespace OMA.Helpers

open OMA.S_mo_50922

theorem mo50922_mem_roots (v w : ℚ) : v ∈ roots w ↔ v ^ 2 = w := by
  unfold roots
  constructor
  · intro h
    split_ifs at h with hs
    · rcases Finset.mem_insert.mp h with h | h
      · rw [h, hs]
      · rw [Finset.mem_singleton.mp h, neg_sq, hs]
    · simp at h
  · intro h
    subst h
    have hs : Rat.sqrt (v ^ 2) = |v| := by rw [sq, Rat.sqrt_eq]
    rw [if_pos (by rw [hs, sq_abs])]
    rw [hs]
    rcases abs_choice v with h | h
    · rw [h]; simp
    · rw [h]; simp

theorem mo50922_mem_lifts (b C D x y : ℚ) :
    (x, y) ∈ lifts b C D ↔ x ^ 2 = b ^ 2 + D - b ^ 2 * C ∧ y ^ 2 = b ^ 2 - D - b ^ 2 * C := by
  unfold lifts
  change (x, y) ∈ (roots _) ×ˢ (roots _) ↔ _
  rw [Finset.mem_product, mo50922_mem_roots, mo50922_mem_roots]

theorem mo50922_part3 (b C D : ℚ) (hb : b ≠ 0) (hc : onConic b C D) (x y : ℚ) :
    (x, y) ∈ lifts b C D ↔ onSurface b x y ∧ projection b x y = (C, D) := by
  rw [mo50922_mem_lifts]
  unfold onConic at hc
  unfold onSurface projection
  have hb2 : (2 : ℚ) * b ^ 2 ≠ 0 := by positivity
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨?_, ?_⟩
    · rw [hx, hy]; linear_combination (-1 : ℚ) * hc
    · rw [hx, hy, Prod.mk.injEq]
      constructor
      · field_simp; ring
      · ring
  · rintro ⟨hs, hp⟩
    rw [Prod.mk.injEq] at hp
    obtain ⟨h1, h2⟩ := hp
    rw [← h1, ← h2]
    constructor
    · field_simp; ring
    · field_simp; ring

theorem mo50922_classification : classification := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    unfold onSurface at h
    nlinarith [sq_nonneg (x * y)]
  · intro b x y hb
    unfold onSurface
    constructor
    · intro h
      have : (x ^ 2 - 1) * (y ^ 2 - 1) = 0 := by rw [hb] at h; linear_combination h
      rcases mul_eq_zero.mp this with h1 | h1
      · left; linarith
      · right; linarith
    · rintro (h | h) <;> rw [hb, h] <;> ring
  · intro b C D hb hc x y
    exact mo50922_part3 b C D hb hc x y
  · intro b x y hb hb4
    constructor
    · intro hs
      set C := (projection b x y).1 with hC
      set D := (projection b x y).2 with hD
      have hb2 : (2 : ℚ) * b ^ 2 ≠ 0 := by positivity
      have hcon : onConic b C D := by
        unfold onConic
        unfold onSurface at hs
        simp only [hC, hD, projection]
        field_simp
        linear_combination (-4 : ℚ) * hs
      have ht : D - b ^ 2 * C ≠ 0 := by
        intro h0
        apply hb4
        unfold onConic at hcon
        have : D = b ^ 2 * C := by linarith
        rw [this] at hcon
        linarith
      refine ⟨D - b ^ 2 * C, ht, ?_⟩
      have hs' : D + b ^ 2 * C = (1 - b ^ 4) / (D - b ^ 2 * C) := by
        rw [eq_div_iff ht]
        unfold onConic at hcon
        linear_combination hcon
      have hlp : lineParam b (D - b ^ 2 * C) = (C, D) := by
        unfold lineParam
        rw [← hs', Prod.mk.injEq]
        constructor
        · field_simp; ring
        · ring
      rw [hlp, mo50922_part3 b C D hb hcon]
      exact ⟨hs, rfl⟩
    · rintro ⟨t, ht, hm⟩
      have hcon : onConic b (lineParam b t).1 (lineParam b t).2 := by
        unfold onConic lineParam
        simp only
        have hb2 : (2 : ℚ) * b ^ 2 ≠ 0 := by positivity
        field_simp
        ring
      exact ((mo50922_part3 b _ _ hb hcon x y).mp hm).1

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_50922.main := OMA.Helpers.mo50922_classification
