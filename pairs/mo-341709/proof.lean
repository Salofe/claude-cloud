import OMAStatements.S_mo_341709

open MeasureTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_341709.main := by
  intro G X _ _ _ μ _ pres m q a coord
  let φ : G → X → X := fun g x => g⁻¹ • x
  have hφ : ∀ g, MeasurePreserving (φ g) μ μ := fun g => pres g⁻¹
  let C : G → (Lp ℂ ∞ μ →ₗᵢ[ℂ] Lp ℂ ∞ μ) := fun g => Lp.compMeasurePreservingₗᵢ ℂ (φ g) (hφ g)
  have hC : ∀ g (f : Lp ℂ ∞ μ), (C g f : X → ℂ) =ᵐ[μ] fun x => f (g⁻¹ • x) :=
    fun g f => Lp.coeFn_compMeasurePreserving f (hφ g)
  have hCC : ∀ g h (f : Lp ℂ ∞ μ), C g (C h f) = C (g * h) f := by
    intro g h f
    apply Lp.ext
    have h1 := hC g (C h f)
    have h2 : (fun x => (C h f : X → ℂ) (g⁻¹ • x)) =ᵐ[μ] fun x => f (h⁻¹ • g⁻¹ • x) :=
      (hφ g).quasiMeasurePreserving.ae_eq_comp (hC h f)
    have h3 := hC (g * h) f
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, mul_inv_rev, mul_smul]
  have hC1 : ∀ f : Lp ℂ ∞ μ, C 1 f = f := by
    intro f
    apply Lp.ext
    filter_upwards [hC 1 f] with x hx
    rw [hx, inv_one, one_smul]
  let α : G → (Lp ℂ ∞ μ ≃ₗᵢ[ℂ] Lp ℂ ∞ μ) := fun g =>
    { toFun := C g
      invFun := C g⁻¹
      map_add' := (C g).map_add
      map_smul' := (C g).map_smul
      left_inv := fun f => by rw [hCC, inv_mul_cancel, hC1]
      right_inv := fun f => by rw [hCC, mul_inv_cancel, hC1]
      norm_map' := (C g).norm_map }
  refine ⟨α, fun g f => hC g f, fun f => hC1 f, fun g h f => (hCC g h f).symm, ?_⟩
  intro g n b f hf
  have h1 := hC g f
  have h2 : (fun x => (f : X → ℂ) (g⁻¹ • x)) =ᵐ[μ]
      fun x => if q n (g⁻¹ • x) = b then (1 : ℂ) else 0 :=
    (hφ g).quasiMeasurePreserving.ae_eq_comp hf
  filter_upwards [h1, h2] with x hx1 hx2
  show (C g f : X → ℂ) x = _
  rw [hx1, hx2]
  have hq : q n (g⁻¹ • x) = q n x - a g n := by
    have := coord g n (g⁻¹ • x)
    rw [smul_inv_smul] at this
    rw [this]; ring
  rw [hq]
  simp only [sub_eq_iff_eq_add]
