import OMAStatements.S_mo_14489
import Mathlib

/-! High powers of `y` lie in `(x,y)^m`, so they vanish in the jet ring. Jet equality of ideals
means `I ⊔ (x,y)^m = J ⊔ (x,y)^m`, which passes to `I • ⊤` by distributivity. -/

namespace OMA.Helpers

open OMA.S_mo_14489

theorem jet14489_add {k : Type*} [Field k] (m : ℕ) (a b : Plane k) (hb : b ∈ jetIdeal k m) :
    jet k m (Ideal.span {a + b}) = jet k m (Ideal.span {a}) := by
  simp only [jet, Ideal.map_span, Set.image_singleton, map_add,
    Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero]

theorem jet14489_ypow {k : Type*} [Field k] (m N : ℕ) (h : m ≤ N) :
    (MvPolynomial.X 1 : Plane k) ^ N ∈ jetIdeal k m := by
  have hy : (MvPolynomial.X 1 : Plane k) ∈
      Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (Plane k)) :=
    Ideal.subset_span (by simp)
  have := Ideal.pow_mem_pow hy m
  rw [show N = (N - m) + m by omega, pow_add]
  exact Ideal.mul_mem_left _ _ this

theorem jet14489_sup {k : Type*} [Field k] (m : ℕ) (I J : Ideal (Plane k))
    (h : jet k m I = jet k m J) : I ⊔ jetIdeal k m = J ⊔ jetIdeal k m := by
  have := congrArg (Ideal.comap (Ideal.Quotient.mk (jetIdeal k m))) h
  simp only [jet] at this
  rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker] at this

theorem jet14489_main :
    (∀ (k : Type) [Field k],
      JetConverges k (fun n => Ideal.span {MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ (n+1)})
        (Ideal.span {MvPolynomial.X 0 ^ 2}) ∧
      JetConverges k (fun n => Ideal.span {MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.X 1 ^ (n-1)}) (Ideal.span {MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1})) ∧
    (∀ (k : Type) [Field k] (I : ℕ → Ideal (Plane k)) (J : Ideal (Plane k)),
      JetConverges k I J → ∀ (M : Type) [AddCommGroup M] [Module (Plane k) M]
      (L : Submodule (Plane k) M),
      ModuleJetConverges (fun n => restrictRelations L (I n)) (restrictRelations L J)) := by
  refine ⟨fun k _ => ⟨fun m => ⟨m, fun n hn => jet14489_add m _ _ (jet14489_ypow m _ (by omega))⟩,
    fun m => ⟨m + 1, fun n hn => jet14489_add m _ _ (jet14489_ypow m _ (by omega))⟩⟩, ?_⟩
  intro k _ I J hIJ M _ _ L m
  obtain ⟨N, hN⟩ := hIJ m
  refine ⟨N, fun n hn => ?_⟩
  have h := jet14489_sup m _ _ (hN n hn)
  simp only [restrictRelations]
  rw [sup_assoc, sup_assoc, ← Submodule.sup_smul, ← Submodule.sup_smul, h]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_14489.main := OMA.Helpers.jet14489_main
