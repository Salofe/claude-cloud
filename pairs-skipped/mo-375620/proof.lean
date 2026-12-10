import OMAStatements.S_mo_375620
import Mathlib

open scoped MvPowerSeries.WithPiTopology
open Filter

namespace OMA.Helpers

open OMA.S_mo_375620

theorem mo375620_coeff_pair (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 1)
      (term 1 ⟨{0, n + 1}, by rw [Finset.card_pair (by omega)]⟩) = -1 := by
  unfold term
  rw [map_smul, map_sum, Finset.sum_pair (by omega)]
  simp [MvPowerSeries.coeff_X, Finsupp.single_left_inj]

theorem mo375620_no_sum (s : Series) : ¬ HasSum (term 1) s := by
  intro h
  have h2 : HasSum (fun J => MvPowerSeries.coeff (Finsupp.single 0 1) (term 1 J))
      (MvPowerSeries.coeff (Finsupp.single 0 1) s) :=
    h.map (MvPowerSeries.coeff (Finsupp.single 0 1) : Series →ₗ[ℤ] ℤ)
      (MvPowerSeries.WithPiTopology.continuous_coeff ℤ _)
  have h3 := h2.summable.tendsto_cofinite_zero
  rw [nhds_discrete, tendsto_pure, eventually_cofinite] at h3
  apply Set.infinite_of_injective_forall_mem (α := ℕ)
    (f := fun n => (⟨{0, n + 1}, by rw [Finset.card_pair (by omega)]⟩ :
      {J : Finset ℕ // J.card = 1 + 1})) _ _ h3
  · intro a b hab
    have e := congrArg Subtype.val hab
    simp only at e
    have : a + 1 ∈ ({0, b + 1} : Finset ℕ) := by rw [← e]; simp
    simp at this
    omega
  · intro n
    simp only [Set.mem_ofPred_eq]
    rw [mo375620_coeff_pair]
    decide

end OMA.Helpers

open OMA.Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375620.main) := by
  rintro ⟨inner, e₁, h1, _, _⟩
  exact mo375620_no_sum (inner 1) (h1 1)
