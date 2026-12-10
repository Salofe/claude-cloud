import OMAStatements.S_mo_287325

/-!
Proof for the MO 287325 statement. If a formula of clauses with at most three literals had exactly
`2^n - 1` models, exactly one assignment `σ` would falsify it, say a clause `c`. The clause mentions
at most three variables, so for `n > 3` some variable `v` does not occur in `c`; flipping `σ` at `v`
gives a second assignment falsifying `c`. Two non-models contradict the count.
-/

namespace OMA.Helpers

open OMA.S_mo_287325

theorem mo287325_main : ∀ n : ℕ, 3 < n → outputs n (2^n - 1) = ∅ := by
  intro n hn
  ext f
  simp only [outputs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  intro hcard
  have hcompl : (models f)ᶜ.card = 1 := by
    rw [Finset.card_compl, hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  obtain ⟨σ, hσ⟩ := Finset.card_eq_one.1 hcompl
  have hσmem : σ ∈ (models f)ᶜ := by rw [hσ]; exact Finset.mem_singleton_self σ
  rw [Finset.mem_compl, models, Finset.mem_filter] at hσmem
  simp only [Finset.mem_univ, true_and, not_forall, not_exists, not_and] at hσmem
  obtain ⟨c, hc, hfail⟩ := hσmem
  have hS : (c.val.image Prod.fst).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Finset.card_image_le.trans c.property) hn
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
  set σ' : Fin n → Bool := Function.update σ v (!σ v) with hσ'
  have hne : σ' ≠ σ := by
    intro h
    have := congrFun h v
    simp [hσ'] at this
  have hσ'mem : σ' ∈ (models f)ᶜ := by
    rw [Finset.mem_compl, models, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, not_forall, not_exists, not_and]
    refine ⟨c, hc, fun l hl => ?_⟩
    have hlv : l.1 ≠ v := fun h => hv (Finset.mem_image.2 ⟨l, hl, h⟩)
    rw [hσ', Function.update_of_ne hlv]
    exact hfail l hl
  rw [hσ] at hσ'mem
  exact hne (Finset.mem_singleton.1 hσ'mem)

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_287325.main := OMA.Helpers.mo287325_main
