import OMAStatements.S_mo_422613
import Mathlib

open OMA.S_mo_422613 in
theorem OMA.solution : type_of% @OMA.S_mo_422613.main := by
  intro D L _ _ _ j ρ _ hsmul U V T W Z _ _ _ _ _ _ _ _ _ _ up down incl inclT ambientDown
    hincl hinclT hchain hcomm hfin x hx a _ hrange
  classical
  -- the vector `v_b` with `incl v_b = ρ (b * a) • x`
  have hspec : ∀ b : Crossed D, incl (Classical.choose (hrange b)) = ρ (b * a) • x :=
    fun b => Classical.choose_spec (hrange b)
  let F : Crossed D →ₗ[D] V :=
    { toFun := fun b => Classical.choose (hrange b)
      map_add' := by
        intro b b'
        apply hincl
        rw [map_add, hspec, hspec, hspec, add_mul, map_add, add_smul]
      map_smul' := by
        intro s b
        apply hincl
        rw [LinearMap.map_smulₛₗ, hspec, hspec, RingHom.id_apply, smul_mul_assoc, hsmul,
          mul_smul] }
  have hF : ∀ b, incl (F b) = ρ (b * a) • x := hspec
  have hker : ∀ b, F b ∈ LinearMap.ker down := by
    intro b
    rw [LinearMap.mem_ker]
    apply hinclT
    rw [← hcomm, hF, map_smul, hx, smul_zero, map_zero]
  let F' : Crossed D →ₗ[D] LinearMap.ker down := F.codRestrict _ hker
  let G := (LinearMap.range (up.codRestrict (LinearMap.ker down)
    (fun y => LinearMap.congr_fun hchain y))).mkQ ∘ₗ F'
  have hG : ¬ Function.Injective G := by
    intro hinj
    haveI := Module.Finite.of_injective G hinj
    have hfinite := Module.Finite.finite_basis
      (SkewMonoidAlgebra.basisSingleOne : Module.Basis (Multiplicative ℤ) D (Crossed D))
    haveI : Infinite (Multiplicative ℤ) :=
      Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
    exact not_finite (Multiplicative ℤ)
  obtain ⟨b, hb0, hGb⟩ : ∃ b, b ≠ 0 ∧ G b = 0 := by
    by_contra hne
    push Not at hne
    exact hG ((injective_iff_map_eq_zero G).mpr fun b hb => by_contra fun h => hne b h hb)
  refine ⟨b, hb0, ?_⟩
  have hmem : F' b ∈ LinearMap.range (up.codRestrict (LinearMap.ker down)
      (fun y => LinearMap.congr_fun hchain y)) := by
    simpa [G] using (Submodule.Quotient.mk_eq_zero _).mp hGb
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hmem
  refine ⟨y, ?_⟩
  rw [← hF]
  congr 1
  have := congrArg Subtype.val hy
  rw [← show (F' b : V) = F b from rfl, ← this]
  rfl
