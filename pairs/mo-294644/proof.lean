import OMAStatements.S_mo_294644

namespace OMA.Helpers

open Polynomial

theorem mo294644_coeff (D : ℕ) (c : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range D, C (c i) * ((X : ℕ[X]) + 1) ^ i).coeff k =
      ∑ i ∈ Finset.range D, c i * i.choose k := by
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, coeff_X_add_one_pow]
  simp

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_294644.main := by
  refine ⟨fun r D a lam k => OMA.Helpers.mo294644_coeff D (fun i => a i lam) k, ?_⟩
  intro h
  obtain ⟨b, hb⟩ := h (fun _ => 1)
  obtain ⟨N, hN⟩ := hb 0
  have h1 := hN N le_rfl
  have h2 := hN (N + 1) (Nat.le_succ N)
  rw [OMA.Helpers.mo294644_coeff] at h1 h2
  simp at h1 h2
  omega
