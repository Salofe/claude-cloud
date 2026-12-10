import OMAStatements.S_mo_7097
import Mathlib

/-!
Disproof of the statement for MathOverflow 7097 (restricting unitary representations of a compact
group to a finite subgroup).

Counterexample: `G` is the dihedral group of order 6 with the discrete topology (a compact Hausdorff
topological group), `H` is its rotation subgroup of order 3, `n = 1`, and `ρ` sends the rotation
`r i` to multiplication by `ω ^ i` on `ℂ^1`, where `ω` is a primitive cube root of unity.
If `π` were a representation of `G` on `ℂ^1` whose restriction to `H` is unitarily equivalent to
`ρ`, then `π (r i)` would be multiplication by `ω ^ i` (an equivalence commutes with scalars).
Since `r 2 = s r 1 s` for the reflection `s = sr 0` with `s * s = 1`, linearity of `π s` gives
`π (r 2) = ω` on `ℂ^1`, while it must be `ω ^ 2`; so `ω ^ 2 = ω`, which forces `ω = 1`.
-/

namespace OMA.Helpers

open DihedralGroup

/-- The space `ℂ^1`. -/
abbrev Line7097 := EuclideanSpace ℂ (Fin 1)

/-- Multiplication by a complex number of norm one, as a unitary map of `ℂ^1`. -/
noncomputable def scal7097 (c : ℂ) (hc : ‖c‖ = 1) : Line7097 ≃ₗᵢ[ℂ] Line7097 :=
  { LinearEquiv.smulOfUnit (Units.mk0 c (by rintro rfl; simp at hc)) with
    norm_map' := fun v => by
      change ‖c • v‖ = ‖v‖
      rw [norm_smul, hc, one_mul] }

theorem scal_apply7097 (c : ℂ) (hc : ‖c‖ = 1) (v : Line7097) : scal7097 c hc v = c • v := rfl

/-- A primitive cube root of unity. -/
noncomputable def om7097 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem om_prim7097 : IsPrimitiveRoot om7097 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)

theorem om_cube7097 : om7097 ^ 3 = 1 := om_prim7097.pow_eq_one

theorem om_norm7097 : ‖om7097‖ = 1 := by
  have h : ‖om7097‖ ^ 3 = 1 := by rw [← norm_pow, om_cube7097, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h

/-- The character on rotations: `r i ↦ ω ^ i`, and `1` on reflections. -/
noncomputable def chi7097 : DihedralGroup 3 → ℂ
  | r i => om7097 ^ i.val
  | sr _ => 1

theorem chi_norm7097 (x : DihedralGroup 3) : ‖chi7097 x‖ = 1 := by
  cases x with
  | r i => simp [chi7097, norm_pow, om_norm7097]
  | sr i => simp [chi7097]

theorem chi_mul7097 (a b : ZMod 3) : chi7097 (r a * r b) = chi7097 (r a) * chi7097 (r b) := by
  have h3 := om_cube7097
  simp only [r_mul_r, chi7097]
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 3, pow_add, pow_mul, h3, one_pow, mul_one]

theorem chi_one7097 : chi7097 1 = 1 := by
  show om7097 ^ (0 : ZMod 3).val = 1
  simp

/-- The rotation subgroup. -/
abbrev Rot7097 : Subgroup (DihedralGroup 3) := Subgroup.zpowers (r 1)

theorem mem_rot7097 {x : DihedralGroup 3} (hx : x ∈ Rot7097) : ∃ i : ZMod 3, x = r i := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  exact ⟨k, r_one_zpow k⟩

/-- The nontrivial character of the rotation subgroup, as a unitary representation on `ℂ^1`. -/
noncomputable def rho7097 : Rot7097 →* (Line7097 ≃ₗᵢ[ℂ] Line7097) where
  toFun h := scal7097 (chi7097 h.1) (chi_norm7097 h.1)
  map_one' := by
    ext v
    simp [scal_apply7097, chi_one7097]
  map_mul' h h' := by
    obtain ⟨a, ha⟩ := mem_rot7097 h.2
    obtain ⟨b, hb⟩ := mem_rot7097 h'.2
    ext v
    simp only [Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, scal_apply7097]
    rw [ha, hb, chi_mul7097, smul_smul]

end OMA.Helpers

open OMA.Helpers DihedralGroup in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_7097.main) := by
  intro hmain
  let _ : TopologicalSpace (DihedralGroup 3) := ⊥
  have : DiscreteTopology (DihedralGroup 3) := ⟨rfl⟩
  have : IsTopologicalGroup (DihedralGroup 3) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  obtain ⟨π, -, U, hU⟩ := hmain (DihedralGroup 3) Rot7097 1 rho7097
  have hpi : ∀ (h : Rot7097) (v : Line7097), π h.1 v = chi7097 h.1 • v := by
    intro h v
    apply U.injective
    rw [show U (chi7097 h.1 • v) = chi7097 h.1 • U v from U.map_smul _ _]
    exact hU h v
  have h1 : (r 1 : DihedralGroup 3) ∈ Rot7097 := Subgroup.mem_zpowers _
  have h2 : (r 2 : DihedralGroup 3) ∈ Rot7097 := ⟨2, by decide⟩
  set e : Line7097 := EuclideanSpace.single 0 1 with he
  have hrel : (r 2 : DihedralGroup 3) = sr 0 * r 1 * sr 0 := by decide
  have key : π (r 2) e = om7097 • e := by
    rw [hrel, map_mul, map_mul]
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [hpi ⟨r 1, h1⟩, LinearIsometryEquiv.map_smul]
    have hs : π (sr 0) (π (sr 0) e) = e := by
      calc π (sr 0) (π (sr 0) e) = (π (sr 0) * π (sr 0)) e := rfl
        _ = π (sr 0 * sr 0) e := by rw [map_mul]
        _ = e := by rw [show (sr 0 * sr 0 : DihedralGroup 3) = 1 by decide, map_one]; rfl
    rw [hs]
    show om7097 ^ (1 : ZMod 3).val • e = om7097 • e
    rw [show (1 : ZMod 3).val = 1 from rfl, pow_one]
  have key2 : π (r 2) e = om7097 ^ 2 • e := by
    rw [hpi ⟨r 2, h2⟩]
    show om7097 ^ (2 : ZMod 3).val • e = om7097 ^ 2 • e
    rw [show (2 : ZMod 3).val = 2 from rfl]
  have he0 : e ≠ 0 := by
    intro h
    have := congrArg (fun w : Line7097 => w 0) h
    simp [he] at this
  have hω : om7097 ^ 2 = om7097 := by
    rw [key] at key2
    exact (smul_left_injective ℂ he0 key2).symm
  have hne1 : om7097 ≠ 1 := om_prim7097.ne_one (by norm_num)
  have hne0 : om7097 ≠ 0 := om_prim7097.ne_zero (by norm_num)
  apply hne1
  have : om7097 * (om7097 - 1) = 0 := by linear_combination hω
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hne0
  · exact sub_eq_zero.1 h
