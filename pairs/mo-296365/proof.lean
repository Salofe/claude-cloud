import OMAStatements.S_mo_296365

open OMA.S_mo_296365

namespace OMA.Helpers

theorem div296365_degree_add {P : Type*} (d : P → ℕ) (D E : P →₀ ℤ) :
    degree d (D + E) = degree d D + degree d E := by
  unfold degree
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p a b; ring

theorem div296365_degree_single {P : Type*} (d : P → ℕ) (p : P) (n : ℤ) :
    degree d (Finsupp.single p n) = n * d p := by
  unfold degree
  rw [Finsupp.sum_single_index]; simp

theorem div296365_term_le {P : Type*} (d : P → ℕ) (E : P →₀ ℤ) (hE : ∀ p, 0 ≤ E p) (p : P) :
    E p * d p ≤ degree d E := by
  unfold degree Finsupp.sum
  by_cases hp : p ∈ E.support
  · exact Finset.single_le_sum (f := fun q => E q * (d q : ℤ))
      (fun q _ => mul_nonneg (hE q) (by positivity)) hp
  · rw [Finsupp.notMem_support_iff.1 hp, zero_mul]
    exact Finset.sum_nonneg (fun q _ => mul_nonneg (hE q) (by positivity))

theorem div296365_finite {P : Type*} (d : P → ℕ) (hd : ∀ p, 0 < d p)
    (hfin : ∀ n : ℕ, Set.Finite {p | d p ≤ n}) (N : ℕ) :
    Set.Finite {E : P →₀ ℤ | (∀ p, 0 ≤ E p) ∧ degree d E = N} := by
  set T := {p | d p ≤ N}
  have hT : T.Finite := hfin N
  have : Finite T := hT.to_subtype
  have hbound : ∀ E : P →₀ ℤ, (∀ p, 0 ≤ E p) → degree d E = N → ∀ p,
      E p ≤ N ∧ (E p ≠ 0 → p ∈ T) := by
    intro E hE hdeg p
    have h1 := div296365_term_le d E hE p
    rw [hdeg] at h1
    have hdp : (1 : ℤ) ≤ d p := by exact_mod_cast hd p
    refine ⟨by nlinarith [hE p], fun hne => ?_⟩
    have hpos : 1 ≤ E p := by have := hE p; omega
    show d p ≤ N
    have : (d p : ℤ) ≤ N := by nlinarith
    exact_mod_cast this
  apply Set.Finite.of_finite_image (f := fun E : P →₀ ℤ => fun p : T => E p)
  · apply Set.Finite.subset (Set.Finite.pi (t := fun _ : T => Set.Icc (0 : ℤ) N)
      (fun _ => Set.finite_Icc _ _))
    rintro _ ⟨E, ⟨hE, hdeg⟩, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    intro p
    exact ⟨hE p, (hbound E hE hdeg p).1⟩
  · intro E1 h1 E2 h2 heq
    ext p
    by_cases hp : p ∈ T
    · exact congrFun heq ⟨p, hp⟩
    · have a := (hbound E1 h1.1 h1.2 p).2
      have b := (hbound E2 h2.1 h2.2 p).2
      have ea : E1 p = 0 := by by_contra hne; exact hp (a hne)
      have eb : E2 p = 0 := by by_contra hne; exact hp (b hne)
      rw [ea, eb]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_296365.main := by
  intro P _ d hd hfin principal g hRR
  obtain ⟨p0⟩ := ‹Nonempty P›
  set N : ℕ := g * d p0
  apply Set.Finite.subset ((OMA.Helpers.div296365_finite d hd hfin N).image
    (fun E => QuotientAddGroup.mk' principal (E - Finsupp.single p0 (g : ℤ))))
  rintro _ ⟨D, hD, rfl⟩
  have hD' : degree d (D + Finsupp.single p0 (g : ℤ)) = N := by
    rw [OMA.Helpers.div296365_degree_add, OMA.Helpers.div296365_degree_single, hD]
    simp [N]
  have hge : (g : ℤ) ≤ degree d (D + Finsupp.single p0 (g : ℤ)) := by
    rw [hD']
    have : g ≤ N := Nat.le_mul_of_pos_right g (hd p0)
    exact_mod_cast this
  obtain ⟨E, hE, hdegE, hmem⟩ := hRR _ hge
  refine ⟨E, ⟨hE, by rw [hdegE, hD']⟩, ?_⟩
  simp only [QuotientAddGroup.mk'_apply]
  rw [QuotientAddGroup.eq]
  have : -(E - Finsupp.single p0 (g : ℤ)) + D = (D + Finsupp.single p0 (g : ℤ)) - E := by abel
  rw [this]
  exact hmem
