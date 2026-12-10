import OMAStatements.S_oeis_a036492

/-!
Disproof of the congruence for A036492 exactly as printed in the entry.

Take `a = 1`, `b = 0`, `c = 0`, so `T = 5`, and `g = 4`: then `24 * 4 = 96 = 1 (mod 5)`, while the
printed modulus is `Q = 5 * 7 ^ ((0 + 2) / 2) = 35`. But `p(4)` is positive and at most the number
`2 ^ 3 = 8` of compositions of `4` (every partition comes from a composition), so `35` does not
divide it.
-/

namespace OMA.Helpers

theorem a036492_card_pos : 0 < Fintype.card (Nat.Partition 4) :=
  Fintype.card_pos_iff.2 ⟨Nat.Partition.indiscrete 4⟩

theorem a036492_card_le : Fintype.card (Nat.Partition 4) ≤ 8 := by
  have h := Fintype.card_le_of_surjective (Nat.Partition.ofComposition 4)
    (Nat.Partition.ofComposition_surj)
  rw [composition_card] at h
  simpa using h

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a036492.main) := by
  intro h
  have h1 := h 1 0 0 4 (by norm_num) (by norm_num)
  have hpos := OMA.Helpers.a036492_card_pos
  have hle := OMA.Helpers.a036492_card_le
  norm_num at h1
  have := Nat.le_of_dvd hpos h1
  omega
