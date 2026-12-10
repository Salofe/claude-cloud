import OMAStatements.S_mo_95260
import Mathlib

/-! Method of steps. Each quadrature iterate is continuous and positive (the integrand is a
nonnegative power of a positive continuous function). Iterates stabilize: `Q (n+1) = Q n` on
`(-∞, n]`, since the integrand only sees `t - 1 ≤ n - 1`. Put `y x = Q ⌈x⌉₊ x`; near `x > 0` it
agrees with `Q (m+1) = h 0 + A ∫₀^z (Q m (t-1))^a`, whose derivative comes from the FTC. -/

namespace OMA.Helpers

open Set MeasureTheory OMA.S_mo_95260

noncomputable def clamp95260 (x : ℝ) : ℝ := max (-1) (min x 0)

theorem clamp95260_mem (x : ℝ) : clamp95260 x ∈ Icc (-1 : ℝ) 0 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem clamp95260_cont : Continuous clamp95260 := by
  unfold clamp95260; fun_prop

theorem quad95260_hc (h : ℝ → ℝ) (hh : ContinuousOn h (Icc (-1) 0)) :
    Continuous fun x => h (max (-1) (min x 0)) :=
  hh.comp_continuous clamp95260_cont clamp95260_mem

theorem quad95260_cp (A a : ℝ) (h : ℝ → ℝ) (ha : 0 < a) (hA : 0 < A)
    (hh : ContinuousOn h (Icc (-1) 0)) (hpos : ∀ x ∈ Icc (-1 : ℝ) 0, 0 < h x) (n : ℕ) :
    Continuous (quadrature A a h n) ∧ ∀ x, 0 < quadrature A a h n x := by
  induction n with
  | zero =>
    exact ⟨quad95260_hc h hh, fun x => hpos _ (clamp95260_mem x)⟩
  | succ n ih =>
    obtain ⟨hc, hp⟩ := ih
    have hg : Continuous fun t => (quadrature A a h n (t - 1)) ^ a :=
      (hc.comp (continuous_id.sub continuous_const)).rpow_const fun _ => Or.inr ha.le
    have hF : Continuous fun u => ∫ t in (0:ℝ)..u, (quadrature A a h n (t - 1)) ^ a :=
      continuous_iff_continuousAt.mpr fun u => (hg.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
    refine ⟨?_, fun x => ?_⟩
    · show Continuous fun x => h (max (-1) (min x 0)) +
        A * (∫ t in (0 : ℝ)..max x 0, (quadrature A a h n (t - 1)) ^ a)
      exact (quad95260_hc h hh).add (continuous_const.mul (hF.comp (continuous_id.max continuous_const)))
    · show 0 < h (max (-1) (min x 0)) +
        A * (∫ t in (0 : ℝ)..max x 0, (quadrature A a h n (t - 1)) ^ a)
      have h1 := hpos _ (clamp95260_mem x)
      have h2 : 0 ≤ ∫ t in (0 : ℝ)..max x 0, (quadrature A a h n (t - 1)) ^ a :=
        intervalIntegral.integral_nonneg (le_max_right _ _) fun t _ => Real.rpow_nonneg (hp _).le _
      unfold clamp95260 at h1
      nlinarith

theorem quad95260_step (A a : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    ∀ x : ℝ, x ≤ n → quadrature A a h (n + 1) x = quadrature A a h n x := by
  induction n with
  | zero =>
    intro x hx
    show h (max (-1) (min x 0)) + A * (∫ t in (0 : ℝ)..max x 0, (quadrature A a h 0 (t - 1)) ^ a) = _
    have hm : max x 0 = 0 := max_eq_right (by exact_mod_cast hx)
    rw [hm, intervalIntegral.integral_same, mul_zero, add_zero]
    rfl
  | succ n ih =>
    intro x hx
    show h (max (-1) (min x 0)) + A * (∫ t in (0 : ℝ)..max x 0, (quadrature A a h (n+1) (t - 1)) ^ a) =
      h (max (-1) (min x 0)) + A * (∫ t in (0 : ℝ)..max x 0, (quadrature A a h n (t - 1)) ^ a)
    congr 2
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (le_max_right _ _)] at ht
    have : t - 1 ≤ n := by
      have := ht.2; push_cast at hx
      rcases le_total x 0 with h0 | h0
      · rw [max_eq_right h0] at this; linarith
      · rw [max_eq_left h0] at this; linarith
    simp only
    rw [ih _ this]

theorem quad95260_stab (A a : ℝ) (h : ℝ → ℝ) (n : ℕ) (x : ℝ) (hx : x ≤ n) :
    ∀ m, n ≤ m → quadrature A a h m x = quadrature A a h n x := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [quad95260_step A a h m x (le_trans hx (by exact_mod_cast hm)), ih]

noncomputable def sol95260 (A a : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ := quadrature A a h ⌈x⌉₊ x

theorem sol95260_eq (A a : ℝ) (h : ℝ → ℝ) (n : ℕ) (x : ℝ) (hx : x ≤ n) :
    sol95260 A a h x = quadrature A a h n x := by
  unfold sol95260
  exact (quad95260_stab A a h ⌈x⌉₊ x (Nat.le_ceil x) n (Nat.ceil_le.mpr hx)).symm

theorem sol95260_ev (A a : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    sol95260 A a h =ᶠ[nhds x] quadrature A a h (⌈x⌉₊ + 1) := by
  have : Iio ((⌈x⌉₊ : ℝ) + 1) ∈ nhds x := Iio_mem_nhds (by linarith [Nat.le_ceil x])
  filter_upwards [this] with z hz
  exact sol95260_eq A a h _ z (by push_cast; exact le_of_lt hz)

end OMA.Helpers

open Set OMA.Helpers OMA.S_mo_95260 in
theorem OMA.solution : type_of% @OMA.S_mo_95260.main := by
  intro A a h hA ha _ hh hpos
  have cp := quad95260_cp A a h ha hA hh hpos
  refine ⟨sol95260 A a h, ?_, ?_, fun x _ => ?_, fun x hx => ?_, fun n x hx => sol95260_eq A a h n x hx⟩
  · intro x _
    exact ((cp _).1.continuousAt.congr (sol95260_ev A a h x).symm).continuousWithinAt
  · intro x hx
    rw [sol95260_eq A a h 0 x (by simpa using hx.2)]
    show h (max (-1) (min x 0)) = h x
    rw [min_eq_left hx.2, max_eq_right hx.1]
  · rw [sol95260_eq A a h ⌈x⌉₊ x (Nat.le_ceil x)]; exact (cp _).2 x
  · set m := ⌈x⌉₊
    obtain ⟨hc, hp⟩ := cp m
    have hg : Continuous fun t => (quadrature A a h m (t - 1)) ^ a :=
      (hc.comp (continuous_id.sub continuous_const)).rpow_const fun _ => Or.inr ha.le
    have hD : HasDerivAt (fun z => h (max (-1) (min 0 0)) +
        A * ∫ t in (0:ℝ)..z, (quadrature A a h m (t - 1)) ^ a)
        (A * (quadrature A a h m (x - 1)) ^ a) x := by
      have := ((hg.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul A
      simpa using this.const_add (h (max (-1) (min 0 0)))
    have hev : sol95260 A a h =ᶠ[nhds x] fun z => h (max (-1) (min 0 0)) +
        A * ∫ t in (0:ℝ)..z, (quadrature A a h m (t - 1)) ^ a := by
      filter_upwards [sol95260_ev A a h x, Ioi_mem_nhds hx] with z hz hz0
      rw [hz]
      show h (max (-1) (min z 0)) + A * (∫ t in (0 : ℝ)..max z 0, (quadrature A a h m (t - 1)) ^ a) = _
      have hz0' : (0:ℝ) < z := hz0
      rw [min_eq_right hz0'.le, max_eq_left hz0'.le, min_self]
    have hy : sol95260 A a h (x - 1) = quadrature A a h m (x - 1) :=
      sol95260_eq A a h m (x - 1) (by linarith [Nat.le_ceil x])
    rw [hy]
    exact hD.congr_of_eventuallyEq hev
