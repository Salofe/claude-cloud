import OMAStatements.S_mo_462317

/-! Proof for MO 462317. In a distributive lattice, `a = a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) = a ⊓ c`.
For integers with `gcd a b = 1`: `a ∣ b c ↔ a ∣ c` (Gauss), and `a ∣ c ↔ a ∣ lcm b c` because
`lcm b c ∣ b c` and `c ∣ lcm b c` on one side and coprimality on the other. -/

namespace OMA.Helpers

theorem mo462317_lattice {L : Type*} [DistribLattice L] [OrderBot L] (a b c : L)
    (h1 : a ⊓ b = ⊥) (h2 : a ≤ b ⊔ c) : a ≤ c := by
  have : a = a ⊓ c := by
    calc a = a ⊓ (b ⊔ c) := (inf_eq_left.2 h2).symm
      _ = a ⊓ b ⊔ a ⊓ c := inf_sup_left _ _ _
      _ = a ⊓ c := by rw [h1, bot_sup_eq]
  rw [this]
  exact inf_le_right

theorem mo462317_int (a b c : ℤ) (h : Int.gcd a b = 1) :
    (a ∣ b * c ↔ a ∣ (Int.lcm b c : ℤ)) ∧ (a ∣ b * c → a ∣ c) := by
  have hc : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.2 h
  have key : a ∣ b * c → a ∣ c := fun hd => hc.dvd_of_dvd_mul_left hd
  refine ⟨⟨fun hd => (key hd).trans (Int.dvd_lcm_right b c), fun hd => ?_⟩, key⟩
  have hl : (Int.lcm b c : ℤ) ∣ b * c := Int.lcm_dvd_mul b c
  exact hd.trans hl

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_462317.main :=
  ⟨fun a b c h1 h2 => OMA.Helpers.mo462317_lattice a b c h1 h2,
    fun a b c h => OMA.Helpers.mo462317_int a b c h⟩
