import OMAStatements.S_oeis_a081053

/-! Proof for the A081053 statement: `k = p^2 + q` forces `p^2 ≤ k ≤ 108`, so `p < 11` and
`q = k - p^2`; the resulting bounded condition is checked by the kernel for `k ≤ 108`. -/

namespace OMA.Helpers

open OMA.S_oeis_a081053

theorem a081053_good_iff (k : Nat) (hk : k ≤ 108) :
    Good k ↔ ∃ p ∈ Finset.range 11, p.Prime ∧ p ^ 2 ≤ k ∧ (k - p ^ 2).Prime := by
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    have hp2 : p ^ 2 ≤ 108 := by omega
    have : p < 11 := by nlinarith
    exact ⟨p, Finset.mem_range.2 this, hp, by omega, by simpa using hq⟩
  · rintro ⟨p, _, hp, hle, hq⟩
    exact ⟨p, k - p ^ 2, hp, hq, by omega⟩

theorem a081053_check : ∀ k ∈ Finset.Icc 1 108,
    ((∃ p ∈ Finset.range 11, p.Prime ∧ p ^ 2 ≤ k ∧ (k - p ^ 2).Prime) ↔ k ∈ terms) := by
  decide +kernel

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a081053.main := by
  intro k hk
  rw [OMA.Helpers.a081053_good_iff k (Finset.mem_Icc.1 hk).2]
  exact OMA.Helpers.a081053_check k hk
