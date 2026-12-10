import OMAStatements.S_mo_265370

/-!
Proof for mo-265370 (Grundy values of the rank-restricted binary matrix coin-turning game).
A move from `x` to `y < x` flips the coins of `x ^^^ y`, whose top bit is a head of `x`. The
proposed value `G = xorValue (labels n r (n*n))` is XOR-linear in the position (`g265_xv_xor`)
and equals the label `lab t` on the one-head board `2^t` (`g265_xv_single`), where `lab t` is the
mex of the values of the boards reachable from `2^t` (all below `2^t`, where the earlier labels
already apply: `g265_xv_labels_mono`). The rank condition is the cardinality test `allowed`
(`g265_allowed_iff`: a matrix over `ZMod 2` of rank `d` has `2^d` image vectors).
* A move `x → y` changes `G` by `G (x ^^^ y) = lab t ^^^ G y'` with `t` the top bit of `x ^^^ y`
  and `y' = (x ^^^ y) - 2^t` a legal option of `2^t`, which is nonzero by the mex property.
* For `v < G x`, let `h` be the top bit of `w = v ^^^ G x`; `G x` has bit `h`, so some head `t` of
  `x` has a label with bit `h` (`g265_support`); then `lab t ^^^ w < lab t` is the value of some
  option `y'` of `2^t`, and the move to `x ^^^ (2^t ^^^ y')` reaches value `v`.
The hypothesis `1 ≤ r` is not needed.
-/

namespace OMA.Helpers

open OMA.S_mo_265370

theorem g265_hi_bit {m x : ℕ} (h1 : x < 2 ^ (m + 1)) (h2 : 2 ^ m ≤ x) :
    x - 2 ^ m = x ^^^ 2 ^ m ∧ x - 2 ^ m < 2 ^ m := by
  have hz : x - 2 ^ m < 2 ^ m := by rw [pow_succ] at h1; omega
  refine ⟨?_, hz⟩
  obtain ⟨z, rfl⟩ : ∃ z, x = 2 ^ m + z := ⟨x - 2 ^ m, by omega⟩
  rw [Nat.add_sub_cancel_left] at hz ⊢
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases lt_trichotomy i m with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h]; simp [h.ne']
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hz]; simp
  · have hlt : 2 ^ m + z < 2 ^ i :=
      lt_of_lt_of_le (by rw [pow_succ] at h1; omega) (Nat.pow_le_pow_right (by norm_num) h)
    rw [Nat.testBit_lt_two_pow hlt, Nat.testBit_lt_two_pow (hz.trans_le
      (Nat.pow_le_pow_right (by norm_num) h.le))]
    simp [h.ne]

theorem g265_ge_iff_bit {m x : ℕ} (h1 : x < 2 ^ (m + 1)) : 2 ^ m ≤ x ↔ x.testBit m = true := by
  constructor
  · intro h
    obtain ⟨z, rfl⟩ : ∃ z, x = 2 ^ m + z := ⟨x - 2 ^ m, by omega⟩
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by rw [pow_succ] at h1; omega)]
    rfl
  · exact Nat.ge_two_pow_of_testBit

theorem g265_xv_zero (L : List ℕ) : xorValue L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [xorValue, ih]

theorem g265_xv_xor (L : List ℕ) : ∀ x y, x < 2 ^ L.length → y < 2 ^ L.length →
    xorValue L (x ^^^ y) = xorValue L x ^^^ xorValue L y := by
  induction L with
  | nil => intro x y hx hy; simp [xorValue]
  | cons a t ih =>
    intro x y hx hy
    simp only [List.length_cons] at hx hy
    have hxy : x ^^^ y < 2 ^ (t.length + 1) := Nat.xor_lt_two_pow hx hy
    have bxy : (x ^^^ y).testBit t.length = (x.testBit t.length ^^ y.testBit t.length) := Nat.testBit_xor _ _ _
    by_cases hxm : 2 ^ t.length ≤ x <;> by_cases hym : 2 ^ t.length ≤ y
    · -- both high
      have bx := (g265_ge_iff_bit hx).1 hxm
      have byy := (g265_ge_iff_bit hy).1 hym
      have hlo : ¬ 2 ^ t.length ≤ x ^^^ y := by
        rw [g265_ge_iff_bit hxy, bxy, bx, byy]; simp
      obtain ⟨ex, ltx⟩ := g265_hi_bit hx hxm
      obtain ⟨ey, lty⟩ := g265_hi_bit hy hym
      have : x ^^^ y = ((x - 2 ^ t.length) ^^^ (y - 2 ^ t.length)) := by
        rw [ex, ey]
        rw [Nat.xor_assoc, Nat.xor_comm (2 ^ t.length) (y ^^^ 2 ^ t.length), Nat.xor_assoc, Nat.xor_self,
          Nat.xor_zero]
      simp only [xorValue, if_neg (not_lt.2 hxm), if_neg (not_lt.2 hym), if_pos (not_le.1 hlo)]
      rw [this, ih _ _ ltx lty]
      apply Nat.eq_of_testBit_eq; intro i
      simp [Nat.testBit_xor, Bool.xor_comm, Bool.xor_left_comm]
    · -- x high, y low
      have bx := (g265_ge_iff_bit hx).1 hxm
      have byy : y.testBit t.length = false := Nat.testBit_lt_two_pow (not_le.1 hym)
      have hhi : 2 ^ t.length ≤ x ^^^ y := by rw [g265_ge_iff_bit hxy, bxy, bx, byy]; rfl
      obtain ⟨ex, ltx⟩ := g265_hi_bit hx hxm
      obtain ⟨exy, ltxy⟩ := g265_hi_bit hxy hhi
      have : (x ^^^ y) - 2 ^ t.length = (x - 2 ^ t.length) ^^^ y := by
        rw [exy, ex, Nat.xor_assoc, Nat.xor_comm y, ← Nat.xor_assoc]
      simp only [xorValue, if_neg (not_lt.2 hxm), if_pos (not_le.1 hym), if_neg (not_lt.2 hhi)]
      rw [this, ih _ _ ltx (not_le.1 hym), Nat.xor_assoc]
    · -- x low, y high
      have bx : x.testBit t.length = false := Nat.testBit_lt_two_pow (not_le.1 hxm)
      have byy := (g265_ge_iff_bit hy).1 hym
      have hhi : 2 ^ t.length ≤ x ^^^ y := by rw [g265_ge_iff_bit hxy, bxy, bx, byy]; rfl
      obtain ⟨ey, lty⟩ := g265_hi_bit hy hym
      obtain ⟨exy, ltxy⟩ := g265_hi_bit hxy hhi
      have : (x ^^^ y) - 2 ^ t.length = x ^^^ (y - 2 ^ t.length) := by
        rw [exy, ey, Nat.xor_assoc]
      simp only [xorValue, if_pos (not_le.1 hxm), if_neg (not_lt.2 hym), if_neg (not_lt.2 hhi)]
      rw [this, ih _ _ (not_le.1 hxm) lty]
      apply Nat.eq_of_testBit_eq; intro i
      simp [Nat.testBit_xor, Bool.xor_comm, Bool.xor_left_comm]
    · -- both low
      have hlo : x ^^^ y < 2 ^ t.length := Nat.xor_lt_two_pow (not_le.1 hxm) (not_le.1 hym)
      simp only [xorValue, if_pos (not_le.1 hxm), if_pos (not_le.1 hym), if_pos hlo]
      exact ih _ _ (not_le.1 hxm) (not_le.1 hym)

theorem g265_labels_length (n r : ℕ) : ∀ k, (labels n r k).length = k
  | 0 => rfl
  | k + 1 => by simp [labels, g265_labels_length n r k]

theorem g265_xv_labels_mono (n r k : ℕ) : ∀ K, k ≤ K → ∀ x, x < 2 ^ k →
    xorValue (labels n r K) x = xorValue (labels n r k) x := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => intro x _; rfl
  | succ K hK ih =>
    intro x hx
    have : x < 2 ^ (labels n r K).length := by
      rw [g265_labels_length]; exact hx.trans_le (Nat.pow_le_pow_right (by norm_num) hK)
    simp only [labels, xorValue, if_pos this]
    exact ih x hx

/-- The label of the one-head board at bit `k`. -/
def g265_lab (n r k : ℕ) : ℕ :=
  mex (((Finset.range (2 ^ k)).filter (fun y => allowed n r (2 ^ k ^^^ y))).image
    (xorValue (labels n r k)))

theorem g265_xv_single (n r K t : ℕ) (ht : t < K) : xorValue (labels n r K) (2 ^ t) = g265_lab n r t := by
  rw [g265_xv_labels_mono n r (t + 1) K ht (2 ^ t) (Nat.pow_lt_pow_right (by norm_num) (by omega))]
  have h1 : ¬ 2 ^ t < 2 ^ (labels n r t).length := by rw [g265_labels_length]; simp
  simp only [labels, xorValue, if_neg h1, g265_labels_length, Nat.sub_self, g265_xv_zero, Nat.xor_zero]
  rw [if_neg (lt_irrefl _)]; rfl

theorem g265_mex_not_mem (s : Finset ℕ) : mex s ∉ s := Nat.find_spec (Infinite.exists_notMem_finset s)

theorem g265_mem_of_lt_mex (s : Finset ℕ) {v : ℕ} (hv : v < mex s) : v ∈ s := by
  by_contra h
  exact Nat.find_min (Infinite.exists_notMem_finset s) hv h

theorem g265_allowed_iff (n r m : ℕ) : allowed n r m = true ↔ (board n m).rank ≤ r := by
  classical
  rw [allowed, decide_eq_true_iff]
  have hcard : (Finset.univ.image (board n m).mulVec).card = 2 ^ (board n m).rank := by
    rw [Matrix.rank]
    have e : (Finset.univ.image (board n m).mulVec) =
        (LinearMap.range (board n m).mulVecLin : Set (Fin n → ZMod 2)).toFinset := by
      ext v; simp [Matrix.mulVecLin_apply, eq_comm]
    rw [e, Set.toFinset_card]
    have h2 := Module.card_eq_pow_finrank (K := ZMod 2)
      (V := LinearMap.range (board n m).mulVecLin)
    rw [ZMod.card] at h2
    convert h2 using 1
    exact Fintype.card_congr (Equiv.refl _)
  rw [hcard]
  exact Nat.pow_le_pow_iff_right (by norm_num)

/-- Top-bit decomposition of a nonzero number. -/
theorem g265_top_split {m : ℕ} (hm : m ≠ 0) :
    2 ^ Nat.log 2 m ≤ m ∧ m < 2 ^ (Nat.log 2 m + 1) ∧ m - 2 ^ Nat.log 2 m < 2 ^ Nat.log 2 m ∧
      m = 2 ^ Nat.log 2 m ^^^ (m - 2 ^ Nat.log 2 m) := by
  have h1 := Nat.pow_log_le_self 2 hm
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
  obtain ⟨e, lt⟩ := g265_hi_bit h2 h1
  refine ⟨h1, h2, lt, ?_⟩
  rw [e]; apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_xor, Bool.xor_left_comm]

theorem g265_xor_lt_of_top {u w h : ℕ} (hu : u.testBit h = true) (hw : w.testBit h = true)
    (hw' : ∀ j, h < j → w.testBit j = false) : u ^^^ w < u := by
  apply Nat.lt_of_testBit h
  · rw [Nat.testBit_xor, hu, hw]; rfl
  · exact hu
  · intro j hj; rw [Nat.testBit_xor, hw' j hj]; simp

theorem g265_top_of_lt {v u : ℕ} (hvu : v < u) :
    ∃ h, (v ^^^ u).testBit h = true ∧ (∀ j, h < j → (v ^^^ u).testBit j = false) ∧
      u.testBit h = true := by
  have hne : v ^^^ u ≠ 0 := by
    intro h0
    have : v = u := by
      apply Nat.eq_of_testBit_eq; intro i
      have := congrArg (fun z => z.testBit i) h0
      simp only [Nat.testBit_xor, Nat.zero_testBit] at this
      cases hv : v.testBit i <;> cases hu : u.testBit i <;> simp_all
    omega
  obtain ⟨h, hh, hab⟩ := Nat.exists_most_significant_bit hne
  refine ⟨h, hh, hab, ?_⟩
  by_contra hu
  rw [Bool.not_eq_true] at hu
  have hv : v.testBit h = true := by
    rw [Nat.testBit_xor, hu] at hh; simpa using hh
  have : u < v := Nat.lt_of_testBit h hu hv (fun j hj => by
    have := hab j hj; rw [Nat.testBit_xor] at this
    cases hvj : v.testBit j <;> cases huj : u.testBit j <;> simp_all)
  omega

theorem g265_support (n r K : ℕ) : ∀ x, x < 2 ^ K → ∀ h,
    (xorValue (labels n r K) x).testBit h = true →
      ∃ t < K, x.testBit t = true ∧ (g265_lab n r t).testBit h = true := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx h hb
    rcases Nat.eq_zero_or_pos x with rfl | hpos
    · rw [g265_xv_zero] at hb; simp at hb
    obtain ⟨h1, h2, h3, h4⟩ := g265_top_split hpos.ne'
    set t := Nat.log 2 x
    set x' := x - 2 ^ t
    have htK : t < K := by
      by_contra hc; push Not at hc
      have := (Nat.pow_le_pow_right (by norm_num : 0 < 2) hc).trans h1; omega
    have hlen : (labels n r K).length = K := g265_labels_length n r K
    have hpowK : 2 ^ t < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) htK
    have hx'K : x' < 2 ^ K := h3.trans hpowK
    have hp1 : 2 ^ t < 2 ^ (labels n r K).length := by rw [hlen]; exact hpowK
    have hp2 : x' < 2 ^ (labels n r K).length := by rw [hlen]; exact hx'K
    rw [h4, g265_xv_xor _ _ _ hp1 hp2, g265_xv_single n r K t htK, Nat.testBit_xor] at hb
    have hxt : x.testBit t = true := (g265_ge_iff_bit h2).1 h1
    cases hl : (g265_lab n r t).testBit h
    · rw [hl] at hb
      simp only [Bool.false_xor] at hb
      obtain ⟨t', ht'K, ht'x, ht'l⟩ := ih x' (by omega) hx'K h hb
      refine ⟨t', ht'K, ?_, ht'l⟩
      have ht't : t' < t := by
        by_contra hc; push Not at hc
        have := Nat.ge_two_pow_of_testBit ht'x
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hc; omega
      rw [h4, Nat.testBit_xor, Nat.testBit_two_pow, ht'x]; simp [ht't.ne']
    · exact ⟨t, htK, hxt, hl⟩

theorem g265_xor_bitwise_eq {a b : ℕ} (h : ∀ i, a.testBit i = b.testBit i) : a = b := Nat.eq_of_testBit_eq h

theorem g265_mainthm (n r : ℕ) : OMA.S_mo_265370.IsGrundy n r (xorValue (labels n r (n * n))) := by
  intro x hx
  have hlen := g265_labels_length n r (n * n)
  have lin : ∀ a b, a < 2 ^ (n * n) → b < 2 ^ (n * n) →
      xorValue (labels n r (n * n)) (a ^^^ b) =
        xorValue (labels n r (n * n)) a ^^^ xorValue (labels n r (n * n)) b := by
    intro a b ha hb
    exact g265_xv_xor _ a b (by rw [hlen]; exact ha) (by rw [hlen]; exact hb)
  constructor
  · intro y hy hrank heq
    have hyK : y < 2 ^ (n * n) := hy.trans hx
    have hm0 : x ^^^ y ≠ 0 := by
      intro h0
      have : y = x := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun z => z.testBit i) h0
        simp only [Nat.testBit_xor, Nat.zero_testBit] at this
        cases hv : x.testBit i <;> cases hu : y.testBit i <;> simp_all
      omega
    obtain ⟨h1, h2, h3, h4⟩ := g265_top_split hm0
    set t := Nat.log 2 (x ^^^ y)
    set y' := (x ^^^ y) - 2 ^ t
    have hmK : x ^^^ y < 2 ^ (n * n) := Nat.xor_lt_two_pow hx hyK
    have htK : t < n * n := by
      by_contra hc; push Not at hc
      have := (Nat.pow_le_pow_right (by norm_num : 0 < 2) hc).trans h1; omega
    have hpowK : 2 ^ t < 2 ^ (n * n) := Nat.pow_lt_pow_right (by norm_num) htK
    have hy'K : y' < 2 ^ (n * n) := h3.trans hpowK
    have e1 := lin x y hx hyK
    have e2 := lin (2 ^ t) y' hpowK hy'K
    rw [← h4, g265_xv_single n r (n * n) t htK] at e2
    rw [heq, Nat.xor_self] at e1
    have hlab : g265_lab n r t = xorValue (labels n r t) y' := by
      rw [← g265_xv_labels_mono n r t (n * n) htK.le y' h3]
      have := e1.symm.trans e2
      apply Nat.eq_of_testBit_eq; intro i
      have := congrArg (fun z => z.testBit i) this
      simp only [Nat.testBit_xor, Nat.zero_testBit] at this
      cases hv : (g265_lab n r t).testBit i <;>
        cases hu : (xorValue (labels n r (n * n)) y').testBit i <;> simp_all
    apply g265_mex_not_mem (((Finset.range (2 ^ t)).filter
      (fun z => allowed n r (2 ^ t ^^^ z))).image (xorValue (labels n r t)))
    change g265_lab n r t ∈ _
    rw [hlab]
    apply Finset.mem_image_of_mem
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨h3, ?_⟩
    rw [← h4]
    exact (g265_allowed_iff n r _).2 hrank
  · intro v hv
    obtain ⟨h, hw, hwtop, hgx⟩ := g265_top_of_lt hv
    obtain ⟨t, htK, hxt, hlt⟩ := g265_support n r (n * n) x hx h hgx
    have hu := g265_xor_lt_of_top hlt hw hwtop
    have hmem := g265_mem_of_lt_mex _ hu
    obtain ⟨y', hy'f, hy'v⟩ := Finset.mem_image.mp hmem
    rw [Finset.mem_filter, Finset.mem_range] at hy'f
    obtain ⟨hy't, hall⟩ := hy'f
    have hpowK : 2 ^ t < 2 ^ (n * n) := Nat.pow_lt_pow_right (by norm_num) htK
    have hy'K : y' < 2 ^ (n * n) := hy't.trans hpowK
    have hdK : 2 ^ t ^^^ y' < 2 ^ (n * n) := Nat.xor_lt_two_pow hpowK hy'K
    have hbits : ∀ j, t < j → (2 ^ t ^^^ y').testBit j = false := by
      intro j hj
      rw [Nat.testBit_xor, Nat.testBit_two_pow,
        Nat.testBit_lt_two_pow (hy't.trans_le (Nat.pow_le_pow_right (by norm_num) hj.le))]
      simp [hj.ne]
    have hdt : (2 ^ t ^^^ y').testBit t = true := by
      rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_lt_two_pow hy't]; simp
    have hylt : x ^^^ (2 ^ t ^^^ y') < x := g265_xor_lt_of_top hxt hdt hbits
    refine ⟨x ^^^ (2 ^ t ^^^ y'), hylt, ?_, ?_⟩
    · have : x ^^^ (x ^^^ (2 ^ t ^^^ y')) = 2 ^ t ^^^ y' := by
        apply Nat.eq_of_testBit_eq; intro i
        simp [Nat.testBit_xor]
      rw [this]
      exact (g265_allowed_iff n r _).1 hall
    · rw [lin x _ hx hdK, lin _ _ hpowK hy'K, g265_xv_single n r (n * n) t htK,
        g265_xv_labels_mono n r t (n * n) htK.le y' hy't, hy'v]
      apply Nat.eq_of_testBit_eq; intro i
      simp [Nat.testBit_xor, Bool.xor_left_comm]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_265370.main := by
  intro n r _
  exact OMA.Helpers.g265_mainthm n r
