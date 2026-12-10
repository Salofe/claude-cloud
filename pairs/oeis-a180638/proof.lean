import OMAStatements.S_oeis_a180638

/-!
Proof for the A180638 statement. For each listed `Z`, rational bounds `lo ≤ Z^(1/3) ≤ hi`
(from `lo^3 ≤ Z ≤ hi^3`) give `k ≤ 1.22 Z + 3.1 Z^(1/3) < k + 1`, hence the floor is `k`.
-/

namespace OMA.Helpers

open OMA.S_oeis_a180638

theorem a180638_cbrt_cube (Z : ℕ) : ((Z : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = Z := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg Z)]
  norm_num

theorem a180638_bound_eq (Z : ℕ) (k : ℤ) (lo hi : ℚ) (h0 : 0 ≤ lo) (h1 : 0 ≤ hi)
    (hlo : lo ^ 3 ≤ (Z : ℚ)) (hhi : (Z : ℚ) ≤ hi ^ 3)
    (hk : (k : ℚ) ≤ 122 / 100 * Z + 31 / 10 * lo) (hk1 : 122 / 100 * Z + 31 / 10 * hi < k + 1) :
    bound Z = k := by
  unfold bound
  set x : ℝ := (Z : ℝ) ^ (1 / 3 : ℝ) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg Z) _
  have hx3 : x ^ 3 = Z := a180638_cbrt_cube Z
  have hlo' : ((lo : ℝ)) ^ 3 ≤ (Z : ℝ) := by exact_mod_cast hlo
  have hhi' : (Z : ℝ) ≤ ((hi : ℝ)) ^ 3 := by exact_mod_cast hhi
  have h0' : (0 : ℝ) ≤ lo := by exact_mod_cast h0
  have hlx : (lo : ℝ) ≤ x := by
    by_contra h
    push Not at h
    have := pow_lt_pow_left₀ h hx0 (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have hxh : x ≤ (hi : ℝ) := by
    by_contra h
    push Not at h
    have hh : (0 : ℝ) ≤ hi := by exact_mod_cast h1
    have := pow_lt_pow_left₀ h hh (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have hk' : (k : ℝ) ≤ 122 / 100 * Z + 31 / 10 * lo := by
    have := (Rat.cast_le (K := ℝ)).mpr hk
    push_cast at this
    linarith
  have hk1' : 122 / 100 * (Z : ℝ) + 31 / 10 * hi < k + 1 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hk1
    push_cast at this
    linarith
  rw [Int.floor_eq_iff]
  constructor <;> norm_num <;> nlinarith

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a180638.main :=
  ⟨a180638_bound_eq 1 4 (10000 / 10000) (10001 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 2 6 (12599 / 10000) (12600 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 3 8 (14422 / 10000) (14423 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 4 9 (15874 / 10000) (15875 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 5 11 (17099 / 10000) (17100 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 6 12 (18171 / 10000) (18172 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 7 14 (19129 / 10000) (19130 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 8 15 (20000 / 10000) (20001 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 9 17 (20800 / 10000) (20801 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 10 18 (21544 / 10000) (21545 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 11 20 (22239 / 10000) (22240 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 12 21 (22894 / 10000) (22895 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 13 23 (23513 / 10000) (23514 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 14 24 (24101 / 10000) (24102 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 15 25 (24662 / 10000) (24663 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 16 27 (25198 / 10000) (25199 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 17 28 (25712 / 10000) (25713 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 18 30 (26207 / 10000) (26208 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 19 31 (26684 / 10000) (26685 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 20 32 (27144 / 10000) (27145 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 21 34 (27589 / 10000) (27590 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 22 35 (28020 / 10000) (28021 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 23 36 (28438 / 10000) (28439 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 24 38 (28844 / 10000) (28845 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 25 39 (29240 / 10000) (29241 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 26 40 (29624 / 10000) (29625 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 27 42 (30000 / 10000) (30001 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 28 43 (30365 / 10000) (30366 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 29 44 (30723 / 10000) (30724 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 30 46 (31072 / 10000) (31073 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 31 47 (31413 / 10000) (31414 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 32 48 (31748 / 10000) (31749 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 33 50 (32075 / 10000) (32076 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 34 51 (32396 / 10000) (32397 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 35 52 (32710 / 10000) (32711 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 36 54 (33019 / 10000) (33020 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 37 55 (33322 / 10000) (33323 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 38 56 (33619 / 10000) (33620 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 39 58 (33912 / 10000) (33913 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 40 59 (34199 / 10000) (34200 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 41 60 (34482 / 10000) (34483 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 42 62 (34760 / 10000) (34761 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 43 63 (35033 / 10000) (35034 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 44 64 (35303 / 10000) (35304 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 45 65 (35568 / 10000) (35569 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 46 67 (35830 / 10000) (35831 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 47 68 (36088 / 10000) (36089 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 48 69 (36342 / 10000) (36343 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 49 71 (36593 / 10000) (36594 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 50 72 (36840 / 10000) (36841 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 51 73 (37084 / 10000) (37085 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 52 75 (37325 / 10000) (37326 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 53 76 (37562 / 10000) (37563 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 54 77 (37797 / 10000) (37798 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 55 78 (38029 / 10000) (38030 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 56 80 (38258 / 10000) (38259 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 57 81 (38485 / 10000) (38486 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 58 82 (38708 / 10000) (38709 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 59 84 (38929 / 10000) (38930 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 60 85 (39148 / 10000) (39149 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 61 86 (39364 / 10000) (39365 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 62 87 (39578 / 10000) (39579 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 63 89 (39790 / 10000) (39791 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 64 90 (39999 / 10000) (40000 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 65 91 (40207 / 10000) (40208 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 66 93 (40412 / 10000) (40413 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 67 94 (40615 / 10000) (40616 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 68 95 (40816 / 10000) (40817 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 69 96 (41015 / 10000) (41016 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 70 98 (41212 / 10000) (41213 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 71 99 (41408 / 10000) (41409 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 72 100 (41601 / 10000) (41602 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    a180638_bound_eq 73 102 (41793 / 10000) (41794 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
