import OMAStatements.S_mo_334336

open Polynomial Cardinal

namespace OMA.Helpers

universe u

theorem line334336_max (K : Type u) [Field K] (a : K) :
    (Ideal.span {X - C a} : Ideal K[X]).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C a)

noncomputable def line334336_pt (K : Type u) [Field K] (a : K) : PrimeSpectrum K[X] :=
  ⟨Ideal.span {X - C a}, (line334336_max K a).isPrime⟩

theorem line334336_inj (K : Type u) [Field K] : Function.Injective (line334336_pt K) := by
  intro a b h
  have h1 : (Ideal.span {X - C a} : Ideal K[X]) = Ideal.span {X - C b} :=
    congrArg PrimeSpectrum.asIdeal h
  have h2 : X - C a ∈ (Ideal.span {X - C b} : Ideal K[X]) := by
    rw [← h1]; exact Ideal.subset_span rfl
  rw [Ideal.mem_span_singleton, dvd_iff_isRoot] at h2
  simp only [IsRoot, eval_sub, eval_X, eval_C] at h2
  exact (sub_eq_zero.1 h2).symm

theorem line334336_card_C : #(PrimeSpectrum ℂ[X]) ≤ 𝔠 := by
  have hinj : Function.Injective
      (fun x : PrimeSpectrum ℂ[X] => Submodule.IsPrincipal.generator x.asIdeal) := by
    intro x y h
    apply PrimeSpectrum.ext
    rw [← Ideal.span_singleton_generator x.asIdeal, ← Ideal.span_singleton_generator y.asIdeal]
    simp only at h
    rw [h]
  calc #(PrimeSpectrum ℂ[X]) ≤ #(ℂ[X]) := Cardinal.mk_le_of_injective hinj
    _ ≤ max #ℂ ℵ₀ := Polynomial.cardinalMk_le_max
    _ = 𝔠 := by rw [Cardinal.mk_complex]; exact max_eq_left Cardinal.aleph0_le_continuum

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_334336.main := by
  refine ⟨?_, ?_⟩
  · intro K _ _ _ hK
    refine ⟨K, ⟨OMA.Helpers.line334336_pt K, OMA.Helpers.line334336_inj K⟩, hK, ?_, ?_⟩
    · rw [dense_iff_closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
      have hv : PrimeSpectrum.vanishingIdeal (Set.range (OMA.Helpers.line334336_pt K)) = ⊥ := by
        rw [eq_bot_iff]
        intro p hp
        rw [PrimeSpectrum.mem_vanishingIdeal] at hp
        rw [Ideal.mem_bot]
        apply Polynomial.funext
        intro a
        have := hp _ ⟨a, rfl⟩
        change p ∈ Ideal.span {X - C a} at this
        rw [Ideal.mem_span_singleton, dvd_iff_isRoot] at this
        simpa using this
      change PrimeSpectrum.zeroLocus
        ((PrimeSpectrum.vanishingIdeal (Set.range (OMA.Helpers.line334336_pt K)) : Ideal K[X]) :
          Set K[X]) = _
      rw [hv]
      exact PrimeSpectrum.zeroLocus_bot
    · intro a
      rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
      exact OMA.Helpers.line334336_max K a
  · rintro ⟨I, f, hI, -, -⟩
    have h1 := Cardinal.lift_mk_le'.2 ⟨f⟩
    rw [Cardinal.lift_uzero] at h1
    exact absurd (h1.trans ((Cardinal.lift_le.2 OMA.Helpers.line334336_card_C).trans_eq
      Cardinal.lift_continuum)) (not_le.2 hI)
