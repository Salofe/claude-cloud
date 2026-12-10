import OMAStatements.S_mo_38411

namespace OMA.Helpers

open Finset in
theorem mo38411_count (k n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, OMA.S_mo_38411.lam k d = (n.primeFactors.card).choose k := by
  classical
  unfold OMA.S_mo_38411.lam
  rw [Finset.sum_boole, ← Finset.card_powersetCard]
  simp only [Nat.cast_id]
  refine Finset.card_nbij' (fun d => d.primeFactors) (fun s => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, -⟩, s, hs, hp, rfl⟩ := hd
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    rw [Nat.primeFactors_prod hp]
    refine ⟨?_, hs⟩
    rw [← Nat.primeFactors_prod hp]
    exact Nat.primeFactors_mono hdn hn.ne'
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hs
    obtain ⟨hsub, hcard⟩ := hs
    have hpr : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors]
    refine ⟨⟨?_, hn.ne'⟩, s, hcard, hpr, rfl⟩
    exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n)
  · intro d hd
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd
    obtain ⟨-, s, -, hp, rfl⟩ := hd
    simp only
    rw [Nat.primeFactors_prod hp]
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hs
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hs.1 hp)

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_38411.main := by
  intro k n hn
  exact OMA.Helpers.mo38411_count k n hn
