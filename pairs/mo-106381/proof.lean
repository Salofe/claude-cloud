import OMAStatements.S_mo_106381
import Mathlib

/-! `BLe x y` says the annihilator of `y` is inside that of `x`. If `p` is an atom and `p x ≠ 0`,
then `p x` is a nonzero class below `p`, so by minimality `p` lies below `p x` and hence below `x`.
With the join of the atoms equivalent to the unit, every nonzero `x` meets some `f n`, which gives
all three conditions. Conversely, a nonzero `z` killed by every `f n` lies above an atom `a`
equivalent to some `f n`, forcing `a z = 0` and then `a a = 0`. -/

open OMA.S_mo_106381

namespace OMA.Helpers

variable {M : Type*} [CommMonoidWithZero M]

theorem atom_le106381 {p x : M} (hp : Atom p) (hpx : p * x ≠ 0) : BLe p x := by
  have h1 : BLe (p * x) p := by
    intro z hz
    rw [mul_right_comm, hz, zero_mul]
  have h2 := hp.2 (p * x) hpx h1
  intro z hz
  apply h2 z
  rw [mul_assoc, hz, mul_zero]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_106381.main := by
  intro M _ _ wedge hw
  constructor
  · rintro ⟨f, hf, hz⟩
    have key : ∀ x : M, x ≠ 0 → ∃ n, f n * x ≠ 0 := by
      intro x hx
      by_contra hc
      simp only [not_exists, not_not] at hc
      have := (hz x).mp ((hw f x).mpr hc)
      rw [one_mul] at this
      exact hx this
    refine ⟨⟨f, hf, fun a ha => ?_⟩, fun x hx => ?_, fun a ha haa => ?_⟩
    · obtain ⟨n, hn⟩ := key a ha.1
      refine ⟨n, OMA.Helpers.atom_le106381 ha (by rwa [mul_comm]),
        OMA.Helpers.atom_le106381 (hf n) hn⟩
    · obtain ⟨n, hn⟩ := key x hx
      exact ⟨f n, hf n, OMA.Helpers.atom_le106381 (hf n) hn⟩
    · obtain ⟨m, hm⟩ := key a ha.1
      exact hm (OMA.Helpers.atom_le106381 (hf m) hm a haa)
  · rintro ⟨⟨f, hf, hall⟩, hab, hsq⟩
    refine ⟨f, hf, fun z => ?_⟩
    rw [hw, one_mul]
    constructor
    · intro h
      by_contra hz0
      obtain ⟨a, ha, haz⟩ := hab z hz0
      obtain ⟨n, han, _⟩ := hall a ha
      have h1 : a * z = 0 := han z (h n)
      have h2 : z * a = 0 := by rwa [mul_comm]
      exact hsq a ha (haz a h2)
    · rintro rfl n
      exact mul_zero _
