import OMAStatements.S_mo_260661
import Mathlib

/-! Let `r n` be a `2^n`-th root of `t` in the algebraic closure. Any automorphism fixes it, since
`σ (r n)` is another `2^n`-th root of `t` and `x ↦ x^(2^n)` is injective in characteristic 2. If
`r m = r n · k` with `n < m` and `k ∈ K`, raising to the power `2^m` gives
`X = X^(2^(m-n)) k^(2^m)` in `F₂(X)`, and comparing degrees gives `1 = 2^(m-n) + 2^m deg k`, which
is impossible by parity. So the classes of the `r n` are pairwise distinct. -/

open OMA.S_mo_260661

namespace OMA.Helpers

instance fact260661 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem charL260661 : CharP L 2 := inferInstance

theorem pow_inj260661 (n : ℕ) {x y : L} (h : x ^ 2 ^ n = y ^ 2 ^ n) : x = y := by
  have := charL260661
  exact (iterateFrobenius L 2 n).injective h

theorem deg_pow260661 (k : K) (hk : k ≠ 0) (j : ℕ) :
    RatFunc.intDegree (k ^ j) = j * RatFunc.intDegree k := by
  induction j with
  | zero => simp [RatFunc.intDegree_one]
  | succ j ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hk) hk, ih]
    push_cast; ring

theorem tne260661 : (algebraMap K L (RatFunc.X)) ≠ 0 := by
  rw [ne_eq, map_eq_zero]; exact RatFunc.X_ne_zero

noncomputable def root260661 (n : ℕ) : L :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (algebraMap K L RatFunc.X)
    (show 0 < 2 ^ n by positivity))

theorem root_spec260661 (n : ℕ) : root260661 n ^ 2 ^ n = algebraMap K L RatFunc.X :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap K L RatFunc.X)
    (show 0 < 2 ^ n by positivity))

theorem root_ne260661 (n : ℕ) : root260661 n ≠ 0 := by
  intro h
  have := root_spec260661 n
  rw [h, zero_pow (by positivity)] at this
  exact tne260661 this.symm

theorem no_rel260661 (n m : ℕ) (hnm : n < m) (k : K) (hk : k ≠ 0) :
    root260661 m ≠ root260661 n * algebraMap K L k := by
  intro h
  have h1 : root260661 m ^ 2 ^ m = (root260661 n * algebraMap K L k) ^ 2 ^ m := by rw [h]
  rw [mul_pow, root_spec260661, show 2 ^ m = 2 ^ n * 2 ^ (m - n) by
    rw [← pow_add, Nat.add_sub_cancel' hnm.le], pow_mul, root_spec260661, ← map_pow, ← map_pow,
    ← map_mul] at h1
  have h2 := (algebraMap K L).injective h1
  have hX : (RatFunc.X : K) ≠ 0 := RatFunc.X_ne_zero
  have h3 := congrArg RatFunc.intDegree h2
  rw [RatFunc.intDegree_mul (pow_ne_zero _ hX) (pow_ne_zero _ hk), deg_pow260661 _ hX,
    deg_pow260661 _ hk, RatFunc.intDegree_X] at h3
  obtain ⟨a, ha⟩ : ∃ a, m - n = a + 1 := ⟨m - n - 1, by omega⟩
  rw [ha] at h3
  have h4 : (1 : ℤ) = 2 * ((2 : ℤ) ^ a + (2 : ℤ) ^ n * 2 ^ a * RatFunc.intDegree k) := by
    rw [h3]; push_cast; ring
  omega

theorem fixed260661 (n : ℕ) : ∀ σ : L ≃ₐ[K] L, σ (root260661 n) = root260661 n := by
  intro σ
  apply pow_inj260661 n
  rw [← map_pow, root_spec260661, AlgEquiv.commutes]

noncomputable def unit260661 (n : ℕ) : fixedUnits :=
  ⟨Units.mk0 (root260661 n) (root_ne260661 n), fixed260661 n⟩

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_260661.main := by
  refine Infinite.of_injective (fun n : ℕ => (QuotientGroup.mk (unit260661 n) :
    fixedUnits ⧸ restriction.range)) ?_
  intro n m hnm
  simp only at hnm
  rw [QuotientGroup.eq] at hnm
  obtain ⟨k, hk⟩ := hnm
  have hval : root260661 m = root260661 n * algebraMap K L (k : K) := by
    have := congrArg (fun u : fixedUnits => ((u : Lˣ) : L)) hk
    simp only [restriction, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Subgroup.coe_mul, Subgroup.coe_inv,
      Units.val_mul, unit260661, Units.val_inv_eq_inv_val, Units.val_mk0] at this
    rw [this]
    field_simp [root_ne260661 n]
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact no_rel260661 n m h k k.ne_zero hval
  · apply no_rel260661 m n h (k : K)⁻¹ (inv_ne_zero k.ne_zero)
    rw [hval, map_inv₀, mul_assoc, mul_inv_cancel₀ (by
      rw [ne_eq, map_eq_zero]; exact k.ne_zero), mul_one]
