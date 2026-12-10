import OMAStatements.S_mo_166286
import Mathlib

namespace OMA.Helpers

open Polynomial

theorem mk166_discr_pb {K : Type*} [Field K] [NumberField K] (pb : PowerBasis ℚ K) (g : ℤ[X])
    (hg : g.Monic) (hmin : minpoly ℚ pb.gen = g.map (Int.castRingHom ℚ)) :
    ((Polynomial.discr g : ℤ) : ℚ) = Algebra.discr ℚ pb.basis := by
  classical
  let E := AlgebraicClosure K
  have hN : g.natDegree = Module.finrank ℚ K := by
    rw [pb.finrank, ← pb.natDegree_minpoly, hmin, hg.natDegree_map]
  set p := minpoly ℚ pb.gen with hp
  have hNpos : 0 < g.natDegree := by rw [hN]; exact Module.finrank_pos
  have hgE : (g.map (algebraMap ℤ E)).natDegree = g.natDegree := hg.natDegree_map _
  have hpE : p.map (algebraMap ℚ E) = g.map (algebraMap ℤ E) := by
    rw [hmin, Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  have hnodup : (p.aroots E).Nodup :=
    nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable ℚ pb.gen))
  let h : E → E := fun x => (p.derivative.map (algebraMap ℚ E)).eval x
  have hprod : ∏ σ : K →ₐ[ℚ] E, h (σ pb.gen) = ((p.aroots E).map h).prod := by
    rw [Fintype.prod_equiv pb.liftEquiv' (fun σ => h (σ pb.gen)) (fun y => h y.1)
      (fun σ => by rw [PowerBasis.liftEquiv'_apply_coe])]
    rw [Finset.prod_mem_multiset _ _ h (fun _ => rfl), Finset.prod_eq_multiset_prod,
      Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  have hres := resultant_eq_prod_eval (g.map (algebraMap ℤ E)) (g.map (algebraMap ℤ E)).derivative
    (g.natDegree - 1) (by rw [← hgE]; exact natDegree_derivative_le _) (IsAlgClosed.splits _)
  rw [hgE, (hg.map _).leadingCoeff, one_pow, one_mul, derivative_map, resultant_map_map,
    resultant_deriv (natDegree_pos_iff_degree_pos.mp hNpos), hg.leadingCoeff, mul_one] at hres
  have hroots : (g.map (algebraMap ℤ E)).roots = p.aroots E := by rw [aroots_def, hpE]
  have hev : (fun x => ((g.derivative).map (algebraMap ℤ E)).eval x) = h := by
    funext x; simp only [h]; rw [← derivative_map, ← hpE, derivative_map]
  rw [hroots, hev, ← hprod] at hres
  apply (algebraMap ℚ E).injective
  rw [Algebra.discr_powerBasis_eq_norm, map_mul, Algebra.norm_eq_prod_embeddings]
  have hσ : ∀ σ : K →ₐ[ℚ] E, σ (aeval pb.gen p.derivative) = h (σ pb.gen) := by
    intro σ; simp only [h]; rw [eval_map_algebraMap, aeval_algHom_apply]
  rw [Finset.prod_congr rfl (fun σ _ => hσ σ)]
  rw [← hres, ← hN]
  have hs : ((-1 : E) ^ (g.natDegree * (g.natDegree - 1) / 2)) *
      ((-1 : E) ^ (g.natDegree * (g.natDegree - 1) / 2)) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [map_mul, map_pow, map_neg, map_one, map_intCast, eq_intCast]
  rw [← mul_assoc, hs, one_mul]

open NumberField in
theorem mk166_discr_cast {K : Type*} [Field K] [NumberField K] {m : ℕ} (v : Fin m → 𝓞 K) :
    ((Algebra.discr ℤ v : ℤ) : ℚ) = Algebra.discr ℚ (fun i => (v i : K)) := by
  rw [Algebra.discr_def, Algebra.discr_def]
  change algebraMap ℤ ℚ _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply]
  rw [eq_intCast, Algebra.coe_trace_int]
  push_cast
  rfl

theorem mk166_fin_transport {K : Type*} [Field K] [NumberField K] (θ : K) (m m' : ℕ) (h : m = m') :
    Algebra.discr ℚ (fun i : Fin m => θ ^ (i : ℕ)) = Algebra.discr ℚ (fun i : Fin m' => θ ^ (i : ℕ)) := by
  subst h; rfl

open NumberField in
theorem mk166_key {K : Type*} [Field K] [NumberField K] (a : 𝓞 K) (N : ℕ)
    (hN : N = Module.finrank ℚ K) (hdeg : (minpoly ℤ a).natDegree = N) :
    Polynomial.discr (minpoly ℤ a) = Algebra.discr ℤ (fun i : Fin N => a ^ (i : ℕ)) := by
  set θ : K := (a : K) with hθ
  have hmin : minpoly ℚ θ = (minpoly ℤ a).map (Int.castRingHom ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (RingOfIntegers.isIntegral_coe a),
      RingOfIntegers.minpoly_coe, algebraMap_int_eq]
  have hmonic : (minpoly ℤ a).Monic := minpoly.monic (RingOfIntegers.isIntegral a)
  have hF : IntermediateField.adjoin ℚ {θ} = ⊤ := by
    rw [Field.primitive_element_iff_minpoly_natDegree_eq, hmin, hmonic.natDegree_map, hdeg, hN]
  have hadj : Algebra.adjoin ℚ {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite ℚ θ),
      hF, IntermediateField.top_toSubalgebra]
  let pb := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ θ) hadj
  have hgen : pb.gen = θ := rfl
  have hdim : pb.dim = N := by
    change (minpoly ℚ θ).natDegree = N
    rw [hmin, hmonic.natDegree_map, hdeg]
  have h1 := mk166_discr_pb pb (minpoly ℤ a) hmonic (by rw [hgen, hmin])
  apply Int.cast_injective (α := ℚ)
  rw [h1, mk166_discr_cast, pb.coe_basis, hgen, mk166_fin_transport θ pb.dim N hdim]
  congr 1

open NumberField in
theorem mk166_of_top {K : Type*} [Field K] [NumberField K] (a : 𝓞 K)
    (h : Algebra.adjoin ℤ ({a} : Set (𝓞 K)) = ⊤) :
    (minpoly ℤ a).natDegree = Module.finrank ℚ K ∧
      Polynomial.discr (minpoly ℤ a) = NumberField.discr K := by
  classical
  let pbZ := PowerBasis.ofAdjoinEqTop' (RingOfIntegers.isIntegral a) h
  have hdim : pbZ.dim = (minpoly ℤ a).natDegree := rfl
  have hfr : pbZ.dim = Module.finrank ℚ K := by
    rw [← pbZ.finrank, RingOfIntegers.rank]
  refine ⟨by rw [← hdim, hfr], ?_⟩
  rw [mk166_key a pbZ.dim hfr hdim.symm, ← NumberField.discr_eq_discr K pbZ.basis, pbZ.coe_basis,
    PowerBasis.ofAdjoinEqTop'_gen]

open NumberField in
theorem mk166_to_top {K : Type*} [Field K] [NumberField K] (a : 𝓞 K) (N : ℕ)
    (hN : N = Module.finrank ℚ K) (hdeg : (minpoly ℤ a).natDegree = N)
    (hd : Polynomial.discr (minpoly ℤ a) = NumberField.discr K) :
    Algebra.adjoin ℤ ({a} : Set (𝓞 K)) = ⊤ := by
  classical
  have hrank : Module.finrank ℤ (𝓞 K) = N := by rw [RingOfIntegers.rank, hN]
  let b0 := Module.finBasisOfFinrankEq ℤ (𝓞 K) hrank
  let v : Fin N → 𝓞 K := fun i => a ^ (i : ℕ)
  let P := b0.toMatrix v
  have hv := Algebra.discr_of_matrix_vecMul (A := ℤ) (⇑b0) P
  rw [Module.Basis.toMatrix_map_vecMul, NumberField.discr_eq_discr K b0] at hv
  have hkey := mk166_key a N hN hdeg
  rw [hd] at hkey
  have hsq : P.det ^ 2 = 1 := by
    have hne := NumberField.discr_ne_zero K
    have : NumberField.discr K * 1 = NumberField.discr K * P.det ^ 2 := by
      rw [mul_one, mul_comm]; exact hkey.trans hv
    exact (mul_left_cancel₀ hne this).symm
  have hunit : IsUnit (b0.det v) := by
    rw [Module.Basis.det_apply]
    exact IsUnit.of_pow_eq_one hsq two_ne_zero
  have hspan := ((Module.Basis.is_basis_iff_det b0).mpr hunit).2
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Submodule.span ℤ (Set.range v) := by rw [hspan]; trivial
  have hle : Submodule.span ℤ (Set.range v) ≤
      Subalgebra.toSubmodule (Algebra.adjoin ℤ ({a} : Set (𝓞 K))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ a) _
  exact hle hx

theorem mk166_finrank {K : Type*} [Field K] [NumberField K] (f : ℤ[X]) (hf : f.Monic)
    (e : AdjoinRoot (f.map (algebraMap ℤ ℚ)) ≃ₐ[ℚ] K) :
    Module.finrank ℚ K = f.natDegree := by
  have hp0 : f.map (algebraMap ℤ ℚ) ≠ 0 := (hf.map _).ne_zero
  rw [← e.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis hp0).finrank,
    AdjoinRoot.powerBasis_dim, hf.natDegree_map]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_166286.main := by
  intro K _ _ f hf _ he
  obtain ⟨e⟩ := he
  have hn := mk166_finrank f hf e
  have hA : ∀ a : NumberField.RingOfIntegers K,
      OMA.S_mo_166286.gpCheck f.natDegree (NumberField.discr K) (minpoly ℤ a) = true ↔
        Algebra.adjoin ℤ ({a} : Set (NumberField.RingOfIntegers K)) = ⊤ := by
    intro a
    simp only [OMA.S_mo_166286.gpCheck, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact mk166_to_top a f.natDegree hn.symm h1 h2
    · intro h
      obtain ⟨h1, h2⟩ := mk166_of_top a h
      exact ⟨h1.trans hn, h2⟩
  refine ⟨hA, fun b => ?_⟩
  constructor
  · rintro ⟨B, c, hc⟩
    simp only [OMA.S_mo_166286.gpStage, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact ⟨_, (hA _).mp hc⟩
  · rintro ⟨a, ha⟩
    set x := b.equivFun a with hxdef
    set B : ℕ := ∑ i, (x i).natAbs with hB
    have hle : ∀ i, (x i).natAbs ≤ B := fun i => by
      rw [hB]
      exact Finset.single_le_sum (f := fun j => (x j).natAbs) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    let c : Fin f.natDegree → Fin (2 * B + 1) := fun i =>
      ⟨(x i + B).toNat, by have := hle i; omega⟩
    have hcx : (fun i => ((c i).val : ℤ) - (B : ℤ)) = x := by
      funext i
      have := hle i
      simp only [c]
      omega
    refine ⟨B, c, ?_⟩
    simp only [OMA.S_mo_166286.gpStage, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcx, hxdef, LinearEquiv.symm_apply_apply]
    exact (hA a).mpr ha

