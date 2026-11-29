/-- Valuation rule: if the remaining parts are coprime to `P` and satisfy `R1 * D = N * R0`,
then `D / gcd D N` is coprime to `P`. -/
theorem upw1052_gv (D N P R0 R1 : ℕ) (hD : 0 < D) (h : R1 * D = N * R0)
    (hc : Nat.Coprime R0 P) : Nat.gcd (D / Nat.gcd D N) P = 1 := by
  have hg : 0 < Nat.gcd D N := Nat.gcd_pos_of_pos_left N hD
  have h1 : Nat.Coprime (D / Nat.gcd D N) (N / Nat.gcd D N) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left D N
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right D N
  have hda : D / Nat.gcd D N = a :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact ha)
  have hdb : N / Nat.gcd D N = b :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact hb)
  rw [hda, hdb] at h1
  rw [hda]
  have h2 : Nat.gcd D N * (b * R0) = Nat.gcd D N * (a * R1) := by
    calc Nat.gcd D N * (b * R0) = (Nat.gcd D N * b) * R0 := by ring
      _ = N * R0 := by rw [← hb]
      _ = R1 * D := h.symm
      _ = R1 * (Nat.gcd D N * a) := by rw [← ha]
      _ = Nat.gcd D N * (a * R1) := by ring
  have h3 : b * R0 = a * R1 := Nat.eq_of_mul_eq_mul_left hg h2
  have h4 : a ∣ b * R0 := ⟨R1, h3⟩
  have h5 : a ∣ R0 := h1.dvd_of_dvd_mul_left h4
  exact Nat.Coprime.coprime_dvd_left h5 hc

theorem upw1052_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hh : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hh) h

/-- One level: loop over the next part `q`, skipping parts that share a factor with `P` and
parts that fail the valuation rule. -/
def upw1052_lev (k : ℕ) (g : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ) : Bool :=
  upw1052_lp k N D (fun q => cond (Nat.beq (Nat.gcd q P) 1 && Nat.blt ((q + 1) * D) (N * q)
      && Nat.beq (Nat.gcd (D * (q + 1) / Nat.gcd (D * (q + 1)) (N * q)) (P * q)) 1)
    (g (P * q) (q + 1) (N * q) (D * (q + 1))) true) 100000 m

theorem upw1052_lev_sound (k : ℕ) (g : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ)
    (hL : upw1052_lev k g P m N D = true) (hm : 1 ≤ m) (hD : 0 < D) (x : ℕ) (hmx : m ≤ x)
    (hb : N * x ^ k ≤ (x + 1) ^ k * D) (hc : Nat.Coprime x P) (hs : (x + 1) * D < N * x)
    (R0 R1 : ℕ) (hR : R1 * (D * (x + 1)) = N * x * R0) (hcR : Nat.Coprime R0 (P * x)) :
    g (P * x) (x + 1) (N * x) (D * (x + 1)) = true := by
  unfold upw1052_lev at hL
  have hf := upw1052_lp_sound k N D _ 100000 m hL hm x hmx hb
  have hc' : Nat.gcd x P = 1 := hc
  have hgv := upw1052_gv (D * (x + 1)) (N * x) (P * x) R0 R1 (Nat.mul_pos hD (by omega)) hR hcR
  simp only [hc', hgv, Nat.beq_refl, upw1052_blt_true hs, Bool.and_self, cond_true] at hf
  exact hf

/-- An even part is a power of two. -/
def upw1052_pt (x : ℕ) : Prop := x % 2 = 0 → ∃ j, x = 2 ^ j

/-- Two parts left, the even one being `T`: fails only if the other part `z` solving
`(1 + T) (1 + z) D = N T z` is admissible. -/
def upw1052_twc (P m N D T : ℕ) : Bool :=
  cond (Nat.blt (D * (1 + T)) (N * T) && Nat.beq (D * (1 + T) % (N * T - D * (1 + T))) 0)
    (!(!(Nat.beq (D * (1 + T) / (N * T - D * (1 + T))) T)
      && Nat.ble m (D * (1 + T) / (N * T - D * (1 + T))) && Nat.ble m T
      && Nat.beq (Nat.gcd (D * (1 + T) / (N * T - D * (1 + T))) T) 1
      && Nat.beq (Nat.gcd (D * (1 + T) / (N * T - D * (1 + T)) * T) P) 1)) true

theorem upw1052_twc_sound (P m N D T z : ℕ) (hT : upw1052_twc P m N D T = true) (hD : 0 < D)
    (h : (1 + T) * (1 + z) * D = N * T * z) (hzT : z ≠ T) (hmz : m ≤ z) (hmT : m ≤ T)
    (hc1 : Nat.Coprime z T) (hc2 : Nat.Coprime (z * T) P) : False := by
  have hz0 : 0 < z := by
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp at h; omega
    · exact hz
  have hA : 0 < D * (1 + T) := Nat.mul_pos hD (by omega)
  have hlt : D * (1 + T) < N * T := by
    have h1 : D * (1 + T) * z < D * (1 + T) * (1 + z) := Nat.mul_lt_mul_of_pos_left (by omega) hA
    have h2 : D * (1 + T) * (1 + z) = N * T * z := by rw [← h]; ring
    rw [h2] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hlt
  have hsub : N * T - D * (1 + T) = s + 1 := by omega
  have hAz : D * (1 + T) = (s + 1) * z := by
    have h2 : D * (1 + T) * (1 + z) = N * T * z := by rw [← h]; ring
    rw [hs] at h2
    nlinarith
  have hdiv : D * (1 + T) / (s + 1) = z := by
    rw [hAz]; exact Nat.mul_div_cancel_left z (by omega)
  have hmod : D * (1 + T) % (s + 1) = 0 := by rw [hAz]; exact Nat.mul_mod_right _ _
  have hc1' : Nat.gcd z T = 1 := hc1
  have hc2' : Nat.gcd (z * T) P = 1 := hc2
  have hne : Nat.beq z T = false := upw1052_beq_false hzT
  unfold upw1052_twc at hT
  rw [hsub, hdiv, hmod, upw1052_blt_true hlt, Nat.ble_eq_true_of_le hmz,
    Nat.ble_eq_true_of_le hmT, hc1', hc2', hne] at hT
  simp at hT

/-- Loop over `T = 2 ^ i` until `T` exceeds `LIM`. -/
def upw1052_twl (P m N D LIM : ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih T => cond (Nat.blt LIM T) true (upw1052_twc P m N D T && ih (2 * T))) fuel

theorem upw1052_twl_succ (P m N D LIM fuel T : ℕ) :
    upw1052_twl P m N D LIM (fuel + 1) T =
      cond (Nat.blt LIM T) true (upw1052_twc P m N D T && upw1052_twl P m N D LIM fuel (2 * T)) :=
  rfl

theorem upw1052_twl_sound (P m N D LIM : ℕ) : ∀ fuel i,
    upw1052_twl P m N D LIM fuel (2 ^ i) = true →
    ∀ j, i ≤ j → 2 ^ j ≤ LIM → upw1052_twc P m N D (2 ^ j) = true := by
  intro fuel
  induction fuel with
  | zero => intro i h; exact absurd h (by simp [upw1052_twl])
  | succ fuel ih =>
    intro i h j hij hj
    rw [upw1052_twl_succ] at h
    have hpow : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hij
    have hb : Nat.blt LIM (2 ^ i) = false := by
      cases hh : Nat.blt LIM (2 ^ i)
      · rfl
      · rw [Nat.blt_eq] at hh; omega
    rw [hb, cond_false, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact h.1
    · rw [← pow_succ'] at h
      exact ih (i + 1) h.2 j hlt hj

def upw1052_tw (P m N D : ℕ) : Bool :=
  upw1052_twl P m N D (D * (1 + 3 * D / (N - D))) 400 2

theorem upw1052_tw_bound (x y N D : ℕ) (hD : 0 < D) (hx : 1 ≤ x) (hxy : x < y)
    (h : (1 + x) * (1 + y) * D = N * x * y) :
    x ≤ D * (1 + 3 * D / (N - D)) ∧ y ≤ D * (1 + 3 * D / (N - D)) := by
  have hb : N * x ^ 2 ≤ (x + 1) ^ 2 * D :=
    upw1052_key 1 x N D (1 + y) y (by omega) h (upw1052_one x y hxy.le)
  have hs := upw1052_strict x N D (1 + y) y hD (by omega) h
  have hND : D < N := by
    rcases Nat.lt_or_ge D N with hc | hc
    · exact hc
    · nlinarith [Nat.mul_le_mul_right x hc]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hND
  have hsub : D + s + 1 - D = s + 1 := by omega
  rw [hsub]
  have hx3 : x * (s + 1) ≤ 3 * D := by
    have h1 : (s + 1) * x * x ≤ 3 * D * x := by nlinarith [Nat.mul_le_mul_left D hx]
    have h2 : (s + 1) * x ≤ 3 * D := Nat.le_of_mul_le_mul_right h1 (by omega)
    linarith
  have hxd : x ≤ 3 * D / (s + 1) := (Nat.le_div_iff_mul_le (by omega)).2 hx3
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hs
  have hy : (1 + x) * D = (t + 1) * y := by
    have h2 : (1 + x) * D * (1 + y) = ((x + 1) * D + t + 1) * y := by
      rw [← ht]; rw [← h]; ring
    nlinarith
  have hy1 : y ≤ (1 + x) * D := by
    rw [hy]; nlinarith
  have hD1 : D * (1 + x) ≤ D * (1 + 3 * D / (s + 1)) := Nat.mul_le_mul_left _ (by omega)
  constructor
  · nlinarith
  · nlinarith

/-- Two parts left: if no even part was chosen yet (`N % 4 = 2`), the even remaining part is a
power of two; otherwise the ordinary loop. -/
def upw1052_L2 (P m N D : ℕ) : Bool :=
  cond (Nat.beq (N % 4) 2) (upw1052_tw P m N D) (upw1052_lev 2 upw1052_L1 P m N D)

theorem upw1052_tw_sound (P m N D : ℕ) (hL : upw1052_tw P m N D = true) (hD : 0 < D)
    (T z : ℕ) (hT : 1 ≤ T) (j : ℕ) (hTj : T = 2 ^ j) (hj : 1 ≤ j)
    (hlim : T ≤ D * (1 + 3 * D / (N - D)))
    (h : (1 + T) * (1 + z) * D = N * T * z) (hzT : z ≠ T) (hmz : m ≤ z) (hmT : m ≤ T)
    (hc1 : Nat.Coprime z T) (hc2 : Nat.Coprime (z * T) P) : False := by
  unfold upw1052_tw at hL
  rw [show (2 : ℕ) = 2 ^ 1 from rfl] at hL
  have hw := upw1052_twl_sound P m N D _ 400 1 hL j hj (hTj ▸ hlim)
  rw [← hTj] at hw
  exact upw1052_twc_sound P m N D T z hw hD h hzT hmz hmT hc1 hc2

theorem upw1052_L2_sound (P m N D : ℕ) (hL : upw1052_L2 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (a1 a2 : ℕ) (hm1 : m ≤ a1) (o1 : a1 < a2)
    (c1 : Nat.Coprime a1 P) (c2 : Nat.Coprime a2 (P * a1))
    (w1 : upw1052_pt a1) (w2 : upw1052_pt a2)
    (heq : (1 + a1) * (1 + a2) * D = N * a1 * a2) : False := by
  unfold upw1052_L2 at hL
  have c21 : Nat.Coprime a2 a1 := Nat.Coprime.coprime_dvd_right (Dvd.intro_left P rfl) c2
  have c2P : Nat.Coprime a2 P := Nat.Coprime.coprime_dvd_right (Dvd.intro a1 rfl) c2
  have cP : Nat.Coprime (a1 * a2) P := Nat.Coprime.mul_left c1 c2P
  have cP' : Nat.Coprime (a2 * a1) P := Nat.Coprime.mul_left c2P c1
  have hbd := upw1052_tw_bound a1 a2 N D hD (by omega) o1 heq
  by_cases hN : N % 4 = 2
  · have hb : Nat.beq (N % 4) 2 = true := by rw [hN]; rfl
    rw [hb, cond_true] at hL
    by_cases h1 : a1 % 2 = 0
    · obtain ⟨j, hj⟩ := w1 h1
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with rfl | hp
        · simp at hj; omega
        · exact hp
      exact upw1052_tw_sound P m N D hL hD a1 a2 (by omega) j hj hj1 hbd.1 heq (by omega)
        (by omega) hm1 c21 cP'
    · have h2 : a2 % 2 = 0 := by
        by_contra h2
        obtain ⟨u, hu⟩ : ∃ u, a1 = 2 * u + 1 := ⟨a1 / 2, by omega⟩
        obtain ⟨v, hv⟩ : ∃ v, a2 = 2 * v + 1 := ⟨a2 / 2, by omega⟩
        obtain ⟨c, hc⟩ : ∃ c, N = 4 * c + 2 := ⟨N / 4, by omega⟩
        subst hu hv hc
        have h3 : (2 * c + 1) * (2 * u + 1) * (2 * v + 1) = 2 * ((u + 1) * (v + 1) * D) := by
          nlinarith
        have h4 := congrArg (· % 2) h3
        simp [Nat.mul_mod, Nat.add_mod] at h4
      obtain ⟨j, hj⟩ := w2 h2
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with rfl | hp
        · simp at hj; omega
        · exact hp
      exact upw1052_tw_sound P m N D hL hD a2 a1 (by omega) j hj hj1 hbd.2
        (by rw [show N * a2 * a1 = N * a1 * a2 by ring, ← heq]; ring) (by omega) hm1 (by omega) c21.symm cP
  · have hb : Nat.beq (N % 4) 2 = false := upw1052_beq_false hN
    rw [hb, cond_false] at hL
    have hb2 : N * a1 ^ 2 ≤ (a1 + 1) ^ 2 * D :=
      upw1052_key 1 a1 N D (1 + a2) a2 (by omega) heq (upw1052_one a1 a2 o1.le)
    have hs := upw1052_strict a1 N D (1 + a2) a2 hD (by omega) heq
    have hf := upw1052_lev_sound 2 upw1052_L1 P m N D hL hm hD a1 hm1 hb2 c1 hs a2 (1 + a2)
      (by rw [← heq]; ring) c2
    exact upw1052_L1_sound _ _ _ _ hf (Nat.mul_pos hD (by omega)) a2 o1 (by rw [← heq]; ring) c2
