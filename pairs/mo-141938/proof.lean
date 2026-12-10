import OMAStatements.S_mo_141938

namespace OMA.Helpers

open Polynomial OMA.S_mo_141938

theorem mo141938_hd (K : Type*) [Field K] (i j : ℕ) :
    (delta K i).comp (hasseDeriv j) = ((i + j).choose j : K) • delta K (i + j) := by
  refine LinearMap.ext fun f => ?_
  simp [delta, hasseDeriv_coeff]

theorem mo141938_hd0 (K : Type*) [Field K] (i : ℕ) :
    (delta K 0).comp (hasseDeriv i) = delta K i := by
  rw [mo141938_hd, zero_add, Nat.choose_self, Nat.cast_one, one_smul]

theorem mo141938_part1 (K : Type*) [Field K] (N : ℕ) (u : Dual K) :
    (∀ f : K[X], X^(N+1) ∣ f → u f = 0) ↔
      ∃ a : ℕ → K, u = ∑ i ∈ Finset.range (N+1), a i • ((delta K 0).comp (hasseDeriv i)) := by
  simp only [mo141938_hd0]
  constructor
  · intro h
    refine ⟨fun i => u (X ^ i), ?_⟩
    apply Polynomial.lhom_ext'
    intro n
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      delta, lcoeff_apply, smul_eq_mul, ← X_pow_eq_monomial, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hn
    · rfl
    · apply h
      exact pow_dvd_pow X (by omega)
  · rintro ⟨a, rfl⟩ f hf
    rw [X_pow_dvd_iff] at hf
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, delta, lcoeff_apply,
      smul_eq_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hf i (Finset.mem_range.mp hi), mul_zero]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_141938.main := by
  intro K _ p _ _
  have hp := (Fact.out : p.Prime)
  refine ⟨OMA.Helpers.mo141938_part1 K, OMA.Helpers.mo141938_hd K, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, OMA.S_mo_141938.delta, Polynomial.lcoeff_apply,
      Polynomial.coeff_derivative, LinearMap.zero_apply]
    have : ((p - 1 : ℕ) : K) + 1 = 0 := by
      have h1 : ((p - 1 : ℕ) : K) + 1 = ((p - 1 + 1 : ℕ) : K) := by push_cast; ring
      rw [h1, Nat.sub_add_cancel hp.one_le, CharP.cast_eq_zero]
    rw [this, mul_zero]
  · exact OMA.Helpers.mo141938_hd0 K p
  · intro h
    have := LinearMap.congr_fun h (Polynomial.X ^ p)
    simp [OMA.S_mo_141938.delta] at this
