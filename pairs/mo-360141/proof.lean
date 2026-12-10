import OMAStatements.S_mo_360141

open Polynomial

namespace OMA.Helpers

variable {R : Type} [CommRing R] [IsDomain R]

theorem pid360141_clear (k : (FractionRing R)[X]) :
    ∃ b : R, b ≠ 0 ∧ ∃ k' : R[X], k'.map (algebraMap R (FractionRing R)) = C (algebraMap R (FractionRing R) b) * k := by
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) k
  refine ⟨b, nonZeroDivisors.ne_zero hbM, IsLocalization.integerNormalization (nonZeroDivisors R) k, ?_⟩
  rw [hb, Algebra.smul_def, Polynomial.algebraMap_apply]

theorem pid360141_inj : Function.Injective (Polynomial.map (algebraMap R (FractionRing R))) :=
  Polynomial.map_injective _ (IsFractionRing.injective R (FractionRing R))

theorem pid360141_map_mem (P : Ideal R[X]) (y : (FractionRing R)[X])
    (hy : y ∈ Ideal.map (mapRingHom (algebraMap R (FractionRing R))) P) :
    ∃ a : R, a ≠ 0 ∧ ∃ p ∈ P, p.map (algebraMap R (FractionRing R)) = C (algebraMap R (FractionRing R) a) * y := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨1, one_ne_zero, p, hp, by simp⟩
  | zero => exact ⟨1, one_ne_zero, 0, P.zero_mem, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨a1, ha1, p1, hp1, e1⟩ := hx
    obtain ⟨a2, ha2, p2, hp2, e2⟩ := hz
    refine ⟨a1 * a2, mul_ne_zero ha1 ha2, C a2 * p1 + C a1 * p2,
      P.add_mem (P.mul_mem_left _ hp1) (P.mul_mem_left _ hp2), ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, e1, e2, map_mul, C_mul]
    ring
  | smul k x _ hx =>
    obtain ⟨a1, ha1, p1, hp1, e1⟩ := hx
    obtain ⟨b, hb, k', ek⟩ := pid360141_clear k
    refine ⟨b * a1, mul_ne_zero hb ha1, k' * p1, P.mul_mem_left _ hp1, ?_⟩
    simp only [Polynomial.map_mul, ek, e1, map_mul, C_mul, smul_eq_mul]
    ring

theorem pid360141_pull (P : Ideal R[X]) (g : R[X])
    (hg : g.map (algebraMap R (FractionRing R)) ∈ Ideal.map (mapRingHom (algebraMap R (FractionRing R))) P) :
    ∃ a : R, a ≠ 0 ∧ C a * g ∈ P := by
  obtain ⟨a, ha, p, hp, e⟩ := pid360141_map_mem P _ hg
  refine ⟨a, ha, ?_⟩
  have : p = C a * g := pid360141_inj (by rw [e]; simp [Polynomial.map_mul, Polynomial.map_C])
  rw [← this]; exact hp

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_360141.main := by
  intro R _ _ P f hcomap hmap
  set φ := mapRingHom (algebraMap R (FractionRing R))
  have hf : f.map (algebraMap R (FractionRing R)) ∈ Ideal.map φ P := by
    rw [hmap]; exact Ideal.subset_span rfl
  obtain ⟨c, hc, hcf⟩ := OMA.Helpers.pid360141_pull P f hf
  refine ⟨fun g => ⟨?_, ?_⟩, ⟨c, hc, hcf⟩, fun hP => ?_⟩
  · rintro ⟨a, ha, hag⟩
    have h1 : φ (C a * g) ∈ Ideal.span {f.map (algebraMap R (FractionRing R))} := by
      rw [← hmap]; exact Ideal.mem_map_of_mem _ hag
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.1 h1
    obtain ⟨b, hb, k', ek⟩ := OMA.Helpers.pid360141_clear k
    refine ⟨b * a, mul_ne_zero hb ha, Ideal.mem_span_singleton'.2 ⟨k', ?_⟩⟩
    apply OMA.Helpers.pid360141_inj
    have hk' : (C a * g).map (algebraMap R (FractionRing R)) =
        k * f.map (algebraMap R (FractionRing R)) := hk.symm
    simp only [Polynomial.map_mul, Polynomial.map_C, map_mul, C_mul, ek] at hk' ⊢
    rw [mul_assoc, ← hk']
    ring
  · rintro ⟨b, hb, hbg⟩
    obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.1 hbg
    refine ⟨c * b, mul_ne_zero hc hb, ?_⟩
    have : C (c * b) * g = h * (C c * f) := by rw [C_mul, mul_assoc, ← hh]; ring
    rw [this]
    exact P.mul_mem_left _ hcf
  · apply le_antisymm
    · intro p hp
      rw [Ideal.mem_comap, ← hmap]; exact Ideal.mem_map_of_mem _ hp
    · intro g hg
      have hg' : g.map (algebraMap R (FractionRing R)) ∈ Ideal.map φ P := by
        rw [hmap]; exact hg
      obtain ⟨a, ha, hag⟩ := OMA.Helpers.pid360141_pull P g hg'
      rcases hP.mem_or_mem hag with h | h
      · exfalso
        have : a ∈ Ideal.comap C P := h
        rw [hcomap] at this
        exact ha ((Submodule.mem_bot R).1 this)
      · exact h
