import OMAStatements.S_mo_394791

namespace OMA.Helpers

open OMA.S_mo_394791

theorem mo394791_main {V : Type*} [AddCommGroup V] [Module ℚ V]
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (L : AddSubgroup V)
    (hs : ∀ x y, B x y = B y x) (hi : ∀ x ∈ L, ∀ y ∈ L, Integral (B x y))
    (he : ∀ x ∈ L, EvenIntegral (B x x)) (a : V) :
    ((∀ y ∈ L, Integral (B a y)) ↔
      ∀ x ∈ translated L a, ∀ y ∈ L, Integral (B x y)) ∧
    ((∀ y ∈ L, Integral (B a y)) ↔
      ∀ x ∈ translated L a, EvenIntegral (B x x - B a a)) ∧
    (∀ b, translated L a = translated L b ↔ b - a ∈ L) ∧
    (∀ T : V ≃ₗ[ℚ] V, (∀ x, T x ∈ L ↔ x ∈ L) →
      T '' translated L a = translated L (T a)) := by
  have hexp : ∀ l, B (a + l) (a + l) - B a a = 2 * B a l + B l l := by
    intro l
    simp only [map_add, LinearMap.add_apply]
    rw [hs l a]
    ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h x hx y hy
    have hx' : x = a + (x - a) := by abel
    obtain ⟨z1, hz1⟩ := h y hy
    obtain ⟨z2, hz2⟩ := hi (x - a) hx y hy
    refine ⟨z1 + z2, ?_⟩
    rw [hx', map_add, LinearMap.add_apply, hz1, hz2]
    push_cast; ring
  · intro h y hy
    have := h a (by simp [translated]) y hy
    exact this
  · intro h x hx
    have hx' : x = a + (x - a) := by abel
    obtain ⟨z1, hz1⟩ := h (x - a) hx
    obtain ⟨w, hw⟩ := he (x - a) hx
    refine ⟨z1 + w, ?_⟩
    rw [hx', hexp, hz1, hw]
    push_cast; ring
  · intro h y hy
    have hmem : a + y ∈ translated L a := by simp [translated, hy]
    obtain ⟨z, hz⟩ := h (a + y) hmem
    obtain ⟨w, hw⟩ := he y hy
    rw [hexp, hw] at hz
    refine ⟨z - w, ?_⟩
    push_cast
    linarith
  · intro b
    constructor
    · intro h
      have hb : b ∈ translated L b := by simp [translated]
      rw [← h] at hb
      have : b - a ∈ L := hb
      exact this
    · intro h
      ext x
      simp only [translated, Set.mem_ofPred_eq]
      constructor
      · intro hx
        have : x - b = (x - a) - (b - a) := by abel
        rw [this]; exact L.sub_mem hx h
      · intro hx
        have : x - a = (x - b) + (b - a) := by abel
        rw [this]; exact L.add_mem hx h
  · intro T hT
    ext y
    simp only [translated, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← map_sub]
      exact (hT _).mpr hx
    · intro hy
      refine ⟨T.symm y, ?_, by simp⟩
      rw [← hT, map_sub, LinearEquiv.apply_symm_apply]
      exact hy

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_394791.main := by
  intro V _ _ B L hs hi he a
  exact OMA.Helpers.mo394791_main B L hs hi he a
