import Mathlib
open PowerSeries

namespace OMA.Helpers

noncomputable def sgpPS (l : List ℤ) : PowerSeries ℤ := PowerSeries.mk fun n => l.getD n 0

theorem sgpPS_nil : sgpPS [] = 0 := by
  ext n; simp [sgpPS]

theorem sgpPS_cons (a : ℤ) (l : List ℤ) : sgpPS (a :: l) = C a + X * sgpPS l := by
  ext n
  rcases n with _ | n
  · simp only [sgpPS, coeff_mk, map_add, coeff_C, coeff_zero_X_mul, List.getD_cons_zero]; simp
  · simp only [sgpPS, coeff_mk, map_add, coeff_C, coeff_succ_X_mul, List.getD_cons_succ]; simp

def sgpAdd : List ℤ → List ℤ → List ℤ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: sgpAdd l m

theorem sgpPS_add (l m : List ℤ) : sgpPS (sgpAdd l m) = sgpPS l + sgpPS m := by
  induction l generalizing m with
  | nil => simp [sgpAdd, sgpPS_nil]
  | cons a l ih =>
    cases m with
    | nil => simp [sgpAdd, sgpPS_nil]
    | cons b m =>
      simp only [sgpAdd, sgpPS_cons, ih, map_add]
      ring

theorem sgpPS_map (a : ℤ) (l : List ℤ) : sgpPS (l.map (a * ·)) = C a * sgpPS l := by
  induction l with
  | nil => simp [sgpPS_nil]
  | cons b l ih =>
    simp only [List.map_cons, sgpPS_cons, ih, map_mul]
    ring

def sgpMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => sgpAdd (m.map (a * ·)) (0 :: sgpMul l m)

theorem sgpPS_mul (l m : List ℤ) : sgpPS (sgpMul l m) = sgpPS l * sgpPS m := by
  induction l with
  | nil => simp [sgpMul, sgpPS_nil]
  | cons a l ih =>
    simp only [sgpMul, sgpPS_add, sgpPS_map, sgpPS_cons, ih, map_zero]
    ring

theorem sgpPS_shift (q : ℕ) (l : List ℤ) :
    sgpPS (List.replicate q 0 ++ l) = X ^ q * sgpPS l := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.replicate_succ, List.cons_append, sgpPS_cons, ih, map_zero]
    ring


theorem sgpPS_replicate_zero (m : ℕ) : sgpPS (List.replicate m 0) = 0 := by
  induction m with
  | zero => simp [sgpPS_nil]
  | succ m ih => rw [List.replicate_succ, sgpPS_cons, ih]; simp

theorem sgpPS_pad (l : List ℤ) (m : ℕ) : sgpPS (l ++ List.replicate m 0) = sgpPS l := by
  induction l with
  | nil => simp [sgpPS_replicate_zero, sgpPS_nil]
  | cons a l ih => rw [List.cons_append, sgpPS_cons, sgpPS_cons, ih]

def sgpPad (B : ℕ) (l : List ℤ) : List ℤ := l ++ List.replicate (B - l.length) 0

theorem sgpPS_padB (B : ℕ) (l : List ℤ) : sgpPS (sgpPad B l) = sgpPS l := sgpPS_pad l _

/-- multiply by `1 - X^q` -/
def sgpSub (q : ℕ) (l : List ℤ) : List ℤ :=
  sgpAdd l (List.replicate q 0 ++ l.map ((-1 : ℤ) * ·))

theorem sgpPS_sub (q : ℕ) (l : List ℤ) : sgpPS (sgpSub q l) = (1 - X ^ q) * sgpPS l := by
  rw [sgpSub, sgpPS_add, sgpPS_shift, sgpPS_map]
  simp only [map_neg, map_one]
  ring

/-- coefficient list of a factor times `1 - X^(k*L)`. -/
def sgpTrunc (k L : ℕ) (e : ℕ → ℤ) : List ℤ :=
  (List.range (k * L + 1)).map fun m =>
    if k ∣ m then (if m < k * L then e (m / k) else e L - e 0) else 0

theorem sgpPS_getD_trunc (k L : ℕ) (e : ℕ → ℤ) (n : ℕ) :
    (sgpTrunc k L e).getD n 0 =
      if n ≤ k * L then (if k ∣ n then (if n < k * L then e (n / k) else e L - e 0) else 0)
      else 0 := by
  unfold sgpTrunc
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : n ≤ k * L
  · rw [List.getElem?_range (by omega), if_pos h]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), if_neg h]; rfl

theorem factor_mul_binom (k L : ℕ) (hk : 0 < k) (hL : 0 < L) (e : ℕ → ℤ)
    (he : ∀ j, 1 ≤ j → e (j + L) = e j) :
    (PowerSeries.mk fun m => if k ∣ m then e (m / k) else 0) * (1 - X ^ (k * L)) =
      sgpPS (sgpTrunc k L e) := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, sgpPS]
  simp only [coeff_mk]
  rw [sgpPS_getD_trunc]
  by_cases hn : k * L ≤ n
  · rw [if_pos hn]
    have hdiv : k ∣ n ↔ k ∣ n - k * L := by
      constructor
      · intro h; exact Nat.dvd_sub h (Dvd.intro L rfl)
      · intro h
        have : n = (n - k * L) + k * L := by omega
        rw [this]; exact Nat.dvd_add h (Dvd.intro L rfl)
    by_cases h : k ∣ n
    · have h2 := hdiv.mp h
      rw [if_pos h, if_pos h2]
      obtain ⟨q, hq⟩ := h2
      have hn' : n = k * (q + L) := by rw [mul_add, ← hq]; omega
      have e1 : n / k = q + L := by rw [hn', Nat.mul_div_cancel_left _ hk]
      have e2 : (n - k * L) / k = q := by rw [hq, Nat.mul_div_cancel_left _ hk]
      rw [e1, e2]
      rcases Nat.eq_zero_or_pos q with hq0 | hq0
      · subst hq0
        have : n = k * L := by rw [hn']; ring
        simp [this]
      · rw [he q hq0]
        have : ¬ n ≤ k * L := by
          intro hle
          have : k * (q + L) ≤ k * L := hn' ▸ hle
          have := Nat.le_of_mul_le_mul_left this hk
          omega
        simp [this]
    · have h2 : ¬ k ∣ n - k * L := fun h' => h (hdiv.mpr h')
      rw [if_neg h, if_neg h2]
      by_cases h3 : n ≤ k * L
      · simp [h3, h]
      · simp [h3]
  · rw [if_neg hn]
    have hlt : n < k * L := by omega
    simp [hlt, le_of_lt hlt]

end OMA.Helpers
