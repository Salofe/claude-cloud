import OMAStatements.S_mo_438565

/-!
Disproof for mo-438565 (the statement's docstring announces a one-closed-point counterexample).
Take `p = 2`, `A = 𝔽₂` and `s = 1`. The field `𝔽₂` has exactly one maximal ideal, `⊥`, so both
products have a single factor. The left side is `1 - 2^(-k) < 1` for the residue degree `k`,
while the right side is `(1 - 2^(-1))⁻¹ = 2`, since the residue field `𝔽₂ ⧸ ⊥` has two elements.
-/

namespace OMA.Helpers

noncomputable instance m438565_uniqueMax : Unique {I : Ideal (ZMod 2) // I.IsMaximal} where
  default := ⟨⊥, Ideal.bot_isMaximal⟩
  uniq := by
    rintro ⟨I, hI⟩
    apply Subtype.ext
    rcases Ideal.eq_bot_or_top I with h | h
    · exact h
    · exact absurd h hI.ne_top

theorem m438565_card : Nat.card (ZMod 2 ⧸ (⊥ : Ideal (ZMod 2))) = 2 := by
  rw [Nat.card_congr (RingEquiv.quotientBot (ZMod 2)).toEquiv]; simp

end OMA.Helpers

open OMA.Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438565.main) := by
  intro h
  have := h 2 (ZMod 2) 1
  rw [tprod_fintype, tprod_fintype, Fintype.prod_unique, Fintype.prod_unique] at this
  simp only [show (default : {I : Ideal (ZMod 2) // I.IsMaximal}).val = ⊥ from rfl,
    m438565_card] at this
  norm_num at this
  have key : ∀ k : ℕ, (1 : ℝ) - ((2 : ℝ) ^ k)⁻¹ ≠ 2 := by
    intro k
    have : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := by positivity
    linarith
  exact key _ this
