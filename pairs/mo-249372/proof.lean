import OMAStatements.S_mo_249372

namespace OMA.Helpers

/-- The binary form of the curve. -/
def mo249372P {K : Type} [Field K] (g : ℕ) (f : Fin (2*g+2) → K) (s t : K) : K :=
  ∑ i : Fin (2*g+2), f i * s^i.val * t^(2*g+1-i.val)

theorem mo249372_hom {K : Type} [Field K] (g : ℕ) (f : Fin (2*g+2) → K) (l s t : K) :
    mo249372P g f (l*s) (l*t) = l^(2*g+1) * mo249372P g f s t := by
  unfold mo249372P
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val ≤ 2*g+1 := Nat.lt_succ_iff.mp i.isLt
  have e : l ^ (2*g+1) = l ^ i.val * l ^ (2*g+1-i.val) := by
    rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [mul_pow, mul_pow, e]
  ring

theorem mo249372_s0 {K : Type} [Field K] (g : ℕ) (f : Fin (2*g+2) → K) (s : K) :
    mo249372P g f s 0 = f (Fin.last (2*g+1)) * s^(2*g+1) := by
  unfold mo249372P
  rw [Finset.sum_eq_single (Fin.last (2*g+1))]
  · simp
  · intro i _ hi
    have hlt : i.val < 2*g+1 := by
      have := i.isLt
      have hne : i.val ≠ 2*g+1 := fun h => hi (Fin.ext (by simpa using h))
      omega
    rw [zero_pow (by omega), mul_zero]
  · simp

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_249372.main := by
  intro K _ g a f hf P C₁ C₂
  have hP : ∀ s t, P s t = OMA.Helpers.mo249372P g f s t := fun s t => rfl
  have hom := OMA.Helpers.mo249372_hom g f
  have hs0 := OMA.Helpers.mo249372_s0 g f
  have e1 : ∀ s t w, C₁ s t w ↔ w^2 = (s+a*t) * OMA.Helpers.mo249372P g f s t := fun _ _ _ => Iff.rfl
  have e2 : ∀ S T W, C₂ S T W ↔ W^2 = T * OMA.Helpers.mo249372P g f (T-a*S) S := fun _ _ _ => Iff.rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s t w
    rw [e1, e2, add_sub_cancel_right]
  · intro S T W
    rw [e1, e2, sub_add_cancel]
  · intro x y h hx
    rw [e1, mul_one] at h
    rw [e2]
    have hl := hom (1 / (x + a)) x 1
    rw [mul_one] at hl
    have h1 : (1 - a * (1 / (x + a)) : K) = (1 / (x + a)) * x := by field_simp; ring
    rw [h1, hl, one_mul, div_pow, ← pow_mul, h, one_div, inv_pow]
    field_simp
    ring
  · intro u v h hu
    rw [e1] at h
    rw [e2]
    have hl := hom (1 / (1 + a * u)) 1 u
    rw [mul_one] at hl
    have h1 : (1 - a * (u / (1 + a * u)) : K) = 1 / (1 + a * u) := by field_simp; ring
    have h2 : (u / (1 + a * u) : K) = (1 / (1 + a * u)) * u := by ring
    rw [h1, h2, hl, one_mul, div_pow, ← pow_mul, h, one_div, inv_pow]
    field_simp
    ring
  · intro r hr
    have hc1 : ∀ w, w ^ 2 = r ^ 2 → C₁ 1 0 w := by
      intro w hw
      rw [e1, hs0, hw, hr]
      ring
    have hc2 : ∀ w, w ^ 2 = r ^ 2 → C₂ 0 1 w := by
      intro w hw
      rw [e2, hw, hr]
      simp [hs0]
    refine ⟨hc1 r rfl, hc1 (-r) (by ring), ?_, by simp, by simp, hc2 r rfl, hc2 (-r) (by ring)⟩
    have : (0 / (1 + a * 0) : K) = 0 := by simp
    rw [this]
    simpa using hc2 r rfl
