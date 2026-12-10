import OMAStatements.S_arxiv_1812_02032

/-!
Proof of the binomial matrix identity mod p (arXiv 1812.02032), for q = p^r.

Lucas's theorem in base q: for x, u < q, C(x + q y, u + q v) ≡ C(x, u) C(y, v) (mod p). It follows
from Mathlib's digit-wise Lucas theorem, since the base-p digits of x + q y below position r are
those of x. For m, k ≤ j ≤ q - 2 write j + m(q - 1) = (j - m) + q m. Then
C(j + m(q - 1), j + k(q - 1)) ≡ C(j - m, j - k) C(m, k), which is 1 when k = m and 0 otherwise.
With m = n - 1 - a, each entry of M is therefore (-1)^j times the indicator of the
antidiagonal a + b + 1 = n.
-/

namespace OMA.Helpers

theorem lucas1812_digit (p r i N : ℕ) (hp : 0 < p) (hi : i < r) :
    N / p ^ i % p = N % p ^ r / p ^ i % p := by
  have h1 : ∀ M : ℕ, M / p ^ i % p = M % (p ^ i * p) / p ^ i := fun M =>
    (Nat.mod_mul_right_div_self M (p ^ i) p).symm
  rw [h1 N, h1 (N % p ^ r)]
  congr 1
  rw [← pow_succ]
  exact (Nat.mod_mod_of_dvd N (pow_dvd_pow p (by omega))).symm

theorem lucas1812_baseq (p r x y u v : ℕ) [Fact p.Prime] (hx : x < p ^ r) (hu : u < p ^ r) :
    Nat.choose (x + p ^ r * y) (u + p ^ r * v) ≡ Nat.choose x u * Nat.choose y v [ZMOD p] := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : 0 < p ^ r := pow_pos hp r
  have h := Choose.choose_modEq_choose_mul_prod_range_choose (p := p)
    (n := x + p ^ r * y) (k := u + p ^ r * v) r
  have hNd : (x + p ^ r * y) / p ^ r = y := by
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hx, zero_add]
  have hKd : (u + p ^ r * v) / p ^ r = v := by
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hu, zero_add]
  have hNm : (x + p ^ r * y) % p ^ r = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hKm : (u + p ^ r * v) % p ^ r = u := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have hprod : ∏ i ∈ Finset.range r, Nat.choose ((x + p ^ r * y) / p ^ i % p) ((u + p ^ r * v) / p ^ i % p)
      = ∏ i ∈ Finset.range r, Nat.choose (x / p ^ i % p) (u / p ^ i % p) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [lucas1812_digit p r i _ hp hi', lucas1812_digit p r i (u + p ^ r * v) hp hi', hNm, hKm]
  rw [hNd, hKd, hprod] at h
  have h2 := Choose.choose_modEq_prod_range_choose (p := p) hx hu
  have h3 : ((Nat.choose y v * ∏ i ∈ Finset.range r, Nat.choose (x / p ^ i % p) (u / p ^ i % p) : ℕ) : ℤ)
      ≡ ((Nat.choose y v : ℕ) : ℤ) * (Nat.choose x u : ℤ) [ZMOD p] := by
    push_cast
    exact Int.ModEq.mul_left _ h2.symm
  have h4 := h.trans (by push_cast at h3 ⊢; exact h3)
  exact h4.trans (by rw [mul_comm])

theorem lucas1812_entry (p r j m k : ℕ) [Fact p.Prime] (hr : 1 ≤ r) (hj : j ≤ p ^ r - 2)
    (hm : m ≤ j) (hk : k ≤ j) :
    ((Nat.choose (j + m * (p ^ r - 1)) (j + k * (p ^ r - 1)) : ℕ) : ZMod p) =
      if k = m then 1 else 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq : 2 ≤ p ^ r := le_trans hp (Nat.le_self_pow (by omega) p)
  have eN : j + m * (p ^ r - 1) = (j - m) + p ^ r * m := by
    rw [Nat.mul_sub_one, mul_comm m (p ^ r)]
    have : m ≤ p ^ r * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  have eK : j + k * (p ^ r - 1) = (j - k) + p ^ r * k := by
    rw [Nat.mul_sub_one, mul_comm k (p ^ r)]
    have : k ≤ p ^ r * k := Nat.le_mul_of_pos_left k (by omega)
    omega
  rw [eN, eK]
  have h := lucas1812_baseq p r (j - m) m (j - k) k (by omega) (by omega)
  have hz := (ZMod.intCast_eq_intCast_iff _ _ p).mpr h
  push_cast at hz
  rw [hz]
  by_cases hkm : k = m
  · subst hkm
    simp
  · rw [if_neg hkm]
    rcases Nat.lt_or_gt_of_ne hkm with hlt | hgt
    · rw [Nat.choose_eq_zero_of_lt (by omega : j - m < j - k)]
      simp
    · rw [Nat.choose_eq_zero_of_lt hgt]
      simp

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_02032.main := by
  intro p r j n hp hr hj hn
  have : Fact p.Prime := ⟨hp⟩
  ext a b
  have ha := a.isLt
  have hb := b.isLt
  simp only [OMA.S_arxiv_1812_02032.M, Matrix.of_apply]
  rw [OMA.Helpers.lucas1812_entry p r j _ _ hr hj (by omega) (by omega),
    OMA.Helpers.lucas1812_entry p r j _ _ hr hj (by omega) (by omega),
    OMA.Helpers.lucas1812_entry p r j _ _ hr hj (by omega) (by omega)]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    by_cases h : (a : ℕ) + a + 1 = n
    · rw [if_pos (by omega : (a : ℕ) = n - (a + 1)), if_pos h, mul_one]
    · rw [if_neg (by omega : ¬ (a : ℕ) = n - (a + 1)), if_neg h, mul_zero]
  · rw [if_neg hab]
    have hab' : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
    rw [if_neg (by omega : ¬ n - (b + 1) = n - (a + 1))]
    by_cases h : (a : ℕ) + b + 1 = n
    · rw [if_pos (by omega : (b : ℕ) = n - (a + 1)), if_pos h]
      ring
    · rw [if_neg (by omega : ¬ (b : ℕ) = n - (a + 1)), if_neg h]
      ring
