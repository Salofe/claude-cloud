import OMAStatements.S_mo_224026
import Mathlib

/-! Rescale `v` so that its `i`-th coordinate is `1` where nonzero (`u`), and take `w = 2u`.
Then `u i ∈ {0,1}` with `u i = 1` exactly where `v i ≠ 0`, while `w i ∈ {0,2}`: the two laws
differ on `{1}`. -/

namespace OMA.Helpers

open MeasureTheory

theorem eig224026 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (e c : ℂ) (x : Fin n → ℂ) (hc : c ≠ 0)
    (h : x ≠ 0 ∧ A.mulVec x = e • x) : c • x ≠ 0 ∧ A.mulVec (c • x) = e • (c • x) :=
  ⟨smul_ne_zero hc h.1, by rw [Matrix.mulVec_smul, h.2, smul_comm]⟩

end OMA.Helpers

open MeasureTheory OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_224026.main := by
  intro Ω _ μ n A ev v i hv heig hpos
  have hvi : Measurable fun ω => v ω i := (measurable_pi_apply i).comp hv
  have hS : MeasurableSet {ω | v ω i = 0} := hvi (measurableSet_singleton 0)
  let s : Ω → ℂ := fun ω => if v ω i = 0 then 1 else (v ω i)⁻¹
  have hs : Measurable s := Measurable.ite hS measurable_const hvi.inv
  have hs0 : ∀ ω, s ω ≠ 0 := fun ω => by
    by_cases h : v ω i = 0
    · simp [s, h]
    · simp [s, h]
  have hui : ∀ ω, s ω * v ω i = if v ω i = 0 then 0 else 1 := fun ω => by
    by_cases h : v ω i = 0
    · simp [s, h]
    · simp [s, h]
  have hmu : Measurable fun ω => s ω • v ω := hs.smul hv
  have hmw : Measurable fun ω => (2 * s ω) • v ω := (measurable_const.mul hs).smul hv
  refine ⟨fun ω => s ω • v ω, fun ω => (2 * s ω) • v ω, hmu, hmw,
    fun ω => eig224026 _ _ _ _ (hs0 ω) (heig ω),
    fun ω => eig224026 _ _ _ _ (mul_ne_zero two_ne_zero (hs0 ω)) (heig ω), ?_⟩
  intro hEq
  have h1 := congrArg (fun m : Measure ℂ => m {1}) hEq
  simp only at h1
  have mu' : Measurable fun ω => (s ω • v ω) i := (measurable_pi_apply i).comp hmu
  have mw' : Measurable fun ω => ((2 * s ω) • v ω) i := (measurable_pi_apply i).comp hmw
  rw [Measure.map_apply mu' (measurableSet_singleton 1),
    Measure.map_apply mw' (measurableSet_singleton 1)] at h1
  have e1 : (fun ω => (s ω • v ω) i) ⁻¹' {1} = {ω | v ω i ≠ 0} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Pi.smul_apply, smul_eq_mul,
      Set.mem_setOf_eq, hui]
    by_cases h : v ω i = 0 <;> simp [h]
  have e2 : (fun ω => ((2 * s ω) • v ω) i) ⁻¹' {1} = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Pi.smul_apply, smul_eq_mul,
      Set.mem_empty_iff_false, iff_false, mul_assoc, hui]
    by_cases h : v ω i = 0 <;> simp [h]
  rw [e1, e2, measure_empty] at h1
  exact hpos h1
