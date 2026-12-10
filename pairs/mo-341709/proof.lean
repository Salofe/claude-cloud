import OMAStatements.S_mo_341709
import Mathlib

namespace OMA.Helpers.Mo341709
open MeasureTheory
open scoped ENNReal

theorem compMP_congr {X : Type} [MeasurableSpace X] {μ : Measure X} {f1 f2 : X → X}
    (h : f1 = f2) (h1 : MeasurePreserving f1 μ μ) (h2 : MeasurePreserving f2 μ μ)
    (F : Lp ℂ ∞ μ) : Lp.compMeasurePreserving f1 h1 F = Lp.compMeasurePreserving f2 h2 F := by
  subst h; rfl

end OMA.Helpers.Mo341709

open scoped ENNReal in
open OMA.Helpers.Mo341709 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_341709.main := by
  intro G X _ _ _ μ _ pres m q a coord
  let K : G → (Lp ℂ ∞ μ →ₗᵢ[ℂ] Lp ℂ ∞ μ) := fun g =>
    Lp.compMeasurePreservingₗᵢ ℂ (fun x : X => g⁻¹ • x) (pres g⁻¹)
  have hK : ∀ g F, (K g F : Lp ℂ ∞ μ) = Lp.compMeasurePreserving (fun x : X => g⁻¹ • x) (pres g⁻¹) F :=
    fun _ _ => rfl
  have hmul : ∀ g h F, K (g * h) F = K g (K h F) := by
    intro g h F
    rw [hK, hK, hK, ← Lp.compMeasurePreserving_comp_apply F (pres h⁻¹) (pres g⁻¹)]
    apply compMP_congr
    funext x
    simp [mul_inv_rev, mul_smul]
  have hone : ∀ F, K 1 F = F := by
    intro F
    rw [hK, compMP_congr (f2 := id) (by funext x; simp) _ (MeasurePreserving.id μ)]
    exact Lp.compMeasurePreserving_id_apply F
  have hsurj : ∀ g, Function.Surjective (K g) := by
    intro g F
    refine ⟨K g⁻¹ F, ?_⟩
    rw [← hmul, mul_inv_cancel, hone]
  refine ⟨fun g => LinearIsometryEquiv.ofSurjective (K g) (hsurj g), ?_, ?_, ?_, ?_⟩
  · intro g f
    exact Lp.coeFn_compMeasurePreserving f (pres g⁻¹)
  · intro f
    exact hone f
  · intro g h f
    exact hmul g h f
  · intro g n b f hf
    have h1 : (K g f : X → ℂ) =ᵐ[μ] (f : X → ℂ) ∘ (fun x : X => g⁻¹ • x) :=
      Lp.coeFn_compMeasurePreserving f (pres g⁻¹)
    have h2 : (f : X → ℂ) ∘ (fun x : X => g⁻¹ • x) =ᵐ[μ]
        (fun x => if q n x = b then (1 : ℂ) else 0) ∘ (fun x : X => g⁻¹ • x) := by
      apply ae_eq_comp (pres g⁻¹).measurable.aemeasurable
      rw [(pres g⁻¹).map_eq]
      exact hf
    refine (h1.trans h2).trans (Filter.Eventually.of_forall fun x => ?_)
    have hc : q n x = q n (g⁻¹ • x) + a g n := by
      rw [← coord g n (g⁻¹ • x), smul_inv_smul]
    simp only [Function.comp_apply]
    have : (q n (g⁻¹ • x) = b) ↔ (q n x = b + a g n) := by
      rw [hc]; constructor
      · intro e; rw [e]
      · intro e; exact add_right_cancel e
    by_cases hb : q n (g⁻¹ • x) = b
    · rw [if_pos hb, if_pos (this.mp hb)]
    · rw [if_neg hb, if_neg (fun e => hb (this.mpr e))]
