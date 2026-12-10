import OMAStatements.S_mo_198088
import Mathlib

open OMA.S_mo_198088

namespace OMA.Helpers

theorem mo198088_map {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (g : ℕ → A) (i : ℕ) : f (invert g i) = invert (fun j => f (g j)) i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [invert, invert, map_mul, AlgHom.commutes, map_sub, map_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    split_ifs
    · rw [map_mul, map_pow, map_natCast, ih j.val (Finset.mem_range.mp j.property)]
    · exact map_zero f

theorem mo198088_first (m i : ℕ) :
    (∑ j ∈ (Finset.range (i+1)).filter (fun j => (j+1) ∣ (i+1)),
        (↑(j+1) : Poly m) * w m j ^ ((i+1)/(j+1))) =
      ∑ k : Fin m, MvPolynomial.X k ^ (i+1) := by
  set g : ℕ → Poly m := fun i => ∑ k : Fin m, MvPolynomial.X k ^ (i+1) with hg
  have hw : ∀ j, w m j = invert g j := fun j => rfl
  rw [Finset.sum_filter, Finset.sum_range_succ, if_pos dvd_rfl, Nat.div_self (Nat.succ_pos i),
    pow_one]
  have hdef := (show w m i = invert g i from rfl)
  rw [invert] at hdef
  rw [Finset.sum_attach (Finset.range i)
    (fun j => if (j+1) ∣ (i+1) then (↑(j+1) : Poly m) * invert g j ^ ((i+1)/(j+1)) else 0)] at hdef
  simp only [hw] at hdef ⊢
  rw [hdef]
  have hinv : (↑(i+1) : Poly m) * algebraMap ℚ (Poly m) ((↑(i+1) : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ (Poly m)), ← map_mul, mul_inv_cancel₀ (by positivity),
      map_one]
  rw [← mul_assoc, hinv, one_mul]
  ring

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_198088.main := by
  refine ⟨mo198088_first, ?_⟩
  intro m n r
  set ψ : Poly m →ₐ[ℚ] Poly m := MvPolynomial.aeval (fun k : Fin m => w m k.val ^ (k.val+1)) with hψ
  set ψ' : Poly m →ₐ[ℚ] Poly m := MvPolynomial.aeval (fun k : Fin m => MvPolynomial.X k ^ (k.val+1))
  have himage : ∀ i, image m i = ψ' (w m i) := by
    intro i
    unfold image w
    rw [mo198088_map]
    congr 1
    funext j
    simp [ψ', map_sum, map_pow, MvPolynomial.aeval_X, ← pow_mul, mul_comm]
  have hkey : ∀ i, MvPolynomial.aeval (fun k : Fin m => w m k.val) (image m i) = ψ (w m i) := by
    intro i
    rw [himage, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
    congr 1
    funext k
    simp [map_pow, MvPolynomial.aeval_X]
  induction r with
  | zero =>
    simp only [formula, map_pow, hkey]
    rw [zero_add, Function.iterate_one, map_pow]
  | succ r ih =>
    rw [formula, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, Function.iterate_succ_apply', ← ih]
    rw [show (fun k : Fin m => (MvPolynomial.aeval (fun k : Fin m => w m k.val)) (image m k.val)) =
      (fun k : Fin m => ψ (w m k.val)) from funext fun k => hkey k.val]
    rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply]
