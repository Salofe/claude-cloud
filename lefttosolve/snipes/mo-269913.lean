import OMAStatements.S_mo_269913
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_269913 Filter Topology

/-- The countable compact set `{0} ∪ {1/(n+1) : n ∈ ℕ}` of reals. -/
def recipSet : Set ℝ := insert 0 (Set.range fun n : ℕ => 1 / ((n : ℝ) + 1))

/-- The metric space `{0} ∪ {1/(n+1)}` with the metric of the real line. -/
abbrev RecipZ : Type := recipSet

/-- The point `1/(n+1)` of `RecipZ`. -/
noncomputable def recipPt (n : ℕ) : RecipZ := ⟨1 / ((n : ℝ) + 1), Set.mem_insert_of_mem _ ⟨n, rfl⟩⟩

lemma recipZ_bounds (z : RecipZ) : 0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ 1 := by
  obtain ⟨x, hx⟩ := z
  rcases hx with rfl | ⟨n, rfl⟩
  · norm_num
  · have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
    refine ⟨by positivity, ?_⟩
    show 1 / ((n : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]
    linarith

lemma recipZ_dist_le_one (x y : RecipZ) : dist x y ≤ 1 := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
  have hx := recipZ_bounds x
  have hy := recipZ_bounds y
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma recipZ_dimH : dimH (Set.univ : Set RecipZ) = 0 := by
  have : Countable RecipZ := ((Set.countable_range _).insert 0).to_subtype
  exact Set.countable_univ.dimH_zero

/-- Pairwise `ρ`-separation of a set. -/
def SepSet {Z : Type} [MetricSpace Z] (ρ : ℝ) (W : Set Z) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ρ ≤ dist x y

/-- Zorn: every separated set extends to a maximal separated set. -/
lemma exists_maxSep_superset {Z : Type} [MetricSpace Z] (ρ : ℝ) (S : Set Z) (hS : SepSet ρ S) :
    ∃ V, S ⊆ V ∧ IsMaxSep ρ V := by
  obtain ⟨m, hSm, hm⟩ := zorn_subset_nonempty {W : Set Z | S ⊆ W ∧ SepSet ρ W} (by
    intro c hc hchain hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s0, hs0⟩ := hne
      exact (hc hs0).1.trans (Set.subset_sUnion_of_mem hs0)
    · intro x hx y hy hxy
      obtain ⟨s1, hs1, hx1⟩ := hx
      obtain ⟨s2, hs2, hy2⟩ := hy
      rcases hchain.total hs1 hs2 with h | h
      · exact (hc hs2).2 x (h hx1) y hy2 hxy
      · exact (hc hs1).2 x hx1 y (h hy2) hxy) S ⟨le_rfl, hS⟩
  refine ⟨m, hSm, hm.prop.2, fun W hmW hW => ?_⟩
  exact Set.Subset.antisymm (hm.2 ⟨hSm.trans hmW, hW⟩ hmW) hmW

/-- A separated subset of `RecipZ` is finite (it lies in `[0, 1]`). -/
lemma recip_sep_finite (ρ : ℝ) (hρ : 0 < ρ) (W : Set RecipZ) (hW : SepSet ρ W) : W.Finite := by
  have hρ2 : 0 < ρ / 2 := by positivity
  refine Set.Finite.of_finite_image (f := fun z : RecipZ => ⌊(z : ℝ) / (ρ / 2)⌋₊)
    ((Set.finite_Iic ⌊1 / (ρ / 2)⌋₊).subset ?_) ?_
  · rintro _ ⟨z, -, rfl⟩
    exact Nat.floor_mono (div_le_div_of_nonneg_right (recipZ_bounds z).2 hρ2.le)
  · intro x hx y hy hxy
    by_contra hne
    have hsep := hW x hx y hy hne
    rw [Subtype.dist_eq, Real.dist_eq] at hsep
    have hx0 := (recipZ_bounds x).1
    have hy0 := (recipZ_bounds y).1
    have a1 := Nat.floor_le (div_nonneg hx0 hρ2.le)
    have a2 := Nat.lt_floor_add_one ((x : ℝ) / (ρ / 2))
    have b1 := Nat.floor_le (div_nonneg hy0 hρ2.le)
    have b2 := Nat.lt_floor_add_one ((y : ℝ) / (ρ / 2))
    dsimp only at hxy
    rw [hxy] at a1 a2
    rw [le_div_iff₀ hρ2] at a1 b1
    rw [div_lt_iff₀ hρ2] at a2 b2
    have : |(x : ℝ) - y| < ρ := by
      rw [abs_sub_lt_iff]; constructor <;> linarith
    linarith

/-- The recipSeed of level `k`: the points `1/(n+1)` with `n < 2^k`. -/
def recipSeed (k : ℤ) : Set RecipZ := recipPt '' Set.Iio (2 ^ k.toNat)

lemma recipSeed_sep (k : ℤ) : SepSet ((1 / 6 : ℝ) ^ k) (recipSeed k) := by
  rintro _ ⟨n, hn, rfl⟩ _ ⟨n', hn', rfl⟩ hne
  have hnn : n ≠ n' := fun h => hne (h ▸ rfl)
  simp only [Set.mem_Iio] at hn hn'
  have hk0 : 0 < k := by
    by_contra h0
    push Not at h0
    have h1 : k.toNat = 0 := Int.toNat_eq_zero.mpr h0
    rw [h1, pow_zero] at hn hn'
    omega
  have hk : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0.le
  rw [← hk, zpow_natCast, Subtype.dist_eq, Real.dist_eq]
  show (1 / 6 : ℝ) ^ k.toNat ≤ |1 / ((n : ℝ) + 1) - 1 / ((n' : ℝ) + 1)|
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hn0' : (0 : ℝ) ≤ n' := n'.cast_nonneg
  have ha2 : (n : ℝ) + 1 ≤ 2 ^ k.toNat := by exact_mod_cast (show n + 1 ≤ 2 ^ k.toNat from hn)
  have hb2 : (n' : ℝ) + 1 ≤ 2 ^ k.toNat := by exact_mod_cast (show n' + 1 ≤ 2 ^ k.toNat from hn')
  have hab : 1 ≤ |((n' : ℝ) + 1) - ((n : ℝ) + 1)| := by
    rcases Nat.lt_or_gt_of_ne hnn with h | h
    · have : (n : ℝ) + 1 ≤ n' := by exact_mod_cast h
      rw [le_abs]; left; linarith
    · have : (n' : ℝ) + 1 ≤ n := by exact_mod_cast h
      rw [le_abs]; right; linarith
  have key : 1 / ((n : ℝ) + 1) - 1 / ((n' : ℝ) + 1)
      = (((n' : ℝ) + 1) - ((n : ℝ) + 1)) / (((n : ℝ) + 1) * ((n' : ℝ) + 1)) := by
    field_simp
  have hprod : ((n : ℝ) + 1) * ((n' : ℝ) + 1) ≤ 4 ^ k.toNat := by
    calc ((n : ℝ) + 1) * ((n' : ℝ) + 1) ≤ 2 ^ k.toNat * 2 ^ k.toNat :=
          mul_le_mul ha2 hb2 (by positivity) (by positivity)
      _ = 4 ^ k.toNat := by rw [← mul_pow]; norm_num
  rw [key, abs_div, abs_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) * ((n' : ℝ) + 1) by positivity)]
  calc (1 / 6 : ℝ) ^ k.toNat ≤ 1 / (((n : ℝ) + 1) * ((n' : ℝ) + 1)) := by
        rw [le_div_iff₀ (by positivity)]
        calc (1 / 6 : ℝ) ^ k.toNat * (((n : ℝ) + 1) * ((n' : ℝ) + 1))
            ≤ (1 / 6 : ℝ) ^ k.toNat * 4 ^ k.toNat :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = (4 / 6 : ℝ) ^ k.toNat := by rw [← mul_pow]; norm_num
          _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    _ ≤ |((n' : ℝ) + 1) - ((n : ℝ) + 1)| / (((n : ℝ) + 1) * ((n' : ℝ) + 1)) := by
        gcongr

lemma recipSeed_maxSep (k : ℤ) : ∃ V : Set RecipZ, recipSeed k ⊆ V ∧ IsMaxSep ((1 / 6 : ℝ) ^ k) V :=
  exists_maxSep_superset _ _ (recipSeed_sep k)

/-- The chosen levels: maximal separated sets containing the seeds. -/
noncomputable def recipLev (k : ℤ) : Set RecipZ := (recipSeed_maxSep k).choose

lemma recipLev_seed (k : ℤ) : recipSeed k ⊆ recipLev k := (recipSeed_maxSep k).choose_spec.1

lemma recipLev_max (k : ℤ) : IsMaxSep ((1 / 6 : ℝ) ^ k) (recipLev k) := (recipSeed_maxSep k).choose_spec.2

lemma recipLev_finite (k : ℤ) : (recipLev k).Finite :=
  recip_sep_finite _ (zpow_pos (by norm_num) k) _ (recipLev_max k).1

/-- The base vertex: level `0`, point `1`. -/
noncomputable def recipBase : Vert recipLev := ⟨0, ⟨recipPt 0, recipLev_seed 0 ⟨0, by simp, rfl⟩⟩⟩

lemma adj_level {a b : Vert recipLev} (h : (hypGraph (1 / 6) recipLev).Adj a b) : |b.1 - a.1| ≤ 1 := by
  simp only [hypGraph, SimpleGraph.fromRel_adj, edgeRel] at h
  obtain ⟨-, (⟨h1, -⟩ | ⟨h1, -⟩) | (⟨h1, -⟩ | ⟨h1, -⟩)⟩ := h <;>
    rw [abs_le] <;> constructor <;> omega

lemma walk_level {a b : Vert recipLev} (w : (hypGraph (1 / 6) recipLev).Walk a b) :
    |b.1 - a.1| ≤ (w.length : ℤ) := by
  induction w with
  | nil => simp
  | cons h w ih =>
    have h1 := adj_level h
    rw [SimpleGraph.Walk.length_cons]
    rw [abs_le] at h1 ih ⊢
    push_cast
    constructor <;> omega

lemma ball_finite (R : ℝ) :
    {p : Vert recipLev | (hypGraph (1 / 6) recipLev).Reachable recipBase p ∧
      ((hypGraph (1 / 6) recipLev).dist recipBase p : ℝ) ≤ R}.Finite := by
  refine ((Set.finite_Icc (-⌈R⌉) ⌈R⌉).biUnion
    (t := fun k => Set.range (fun v : recipLev k => (⟨k, v⟩ : Vert recipLev))) (fun k _ => ?_)).subset ?_
  · have := (recipLev_finite k).to_subtype
    exact Set.finite_range _
  · rintro p ⟨hr, hd⟩
    obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
    have h1 := walk_level w
    have hlen : ((w.length : ℤ) : ℝ) ≤ ((⌈R⌉ : ℤ) : ℝ) := by
      push_cast
      rw [hw]
      exact hd.trans (Int.le_ceil R)
    have hlen' : (w.length : ℤ) ≤ ⌈R⌉ := by exact_mod_cast hlen
    have hb : recipBase.1 = 0 := rfl
    rw [hb, sub_zero, abs_le] at h1
    exact Set.mem_iUnion₂.mpr ⟨p.1, Set.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨p.2, rfl⟩⟩

lemma near_point {Z : Type} [MetricSpace Z] {ρ : ℝ} {V : Set Z} (hV : IsMaxSep ρ V)
    (hρ : 0 < ρ) (v : Z) : ∃ w ∈ V, dist v w < ρ := by
  by_contra hcon
  push Not at hcon
  have hins : insert v V = V := hV.2 (insert v V) (Set.subset_insert _ _) (by
    intro x hx y hy hxy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hcon y hy
    · rw [dist_comm]; exact hcon x hx
    · exact hV.1 x hx y hy hxy)
  have hv : v ∈ V := hins ▸ Set.mem_insert v V
  have := hcon v hv
  rw [dist_self] at this
  linarith

lemma reach_level (m : ℕ) : ∀ p : Vert recipLev, p.1 = (m : ℤ) →
    ∃ w : (hypGraph (1 / 6) recipLev).Walk recipBase p, w.length ≤ m + 1 := by
  induction m with
  | zero =>
    rintro ⟨k, v⟩ hk
    simp only [Nat.cast_zero] at hk
    subst hk
    by_cases hpx : recipBase = ⟨0, v⟩
    · exact ⟨(SimpleGraph.Walk.nil).copy rfl hpx, by simp⟩
    · have hadj : (hypGraph (1 / 6) recipLev).Adj recipBase ⟨0, v⟩ := by
        rw [hypGraph, SimpleGraph.fromRel_adj]
        refine ⟨hpx, Or.inl (Or.inl ⟨rfl, (v : RecipZ), ?_, ?_⟩)⟩
        · rw [Metric.mem_closedBall]
          show dist (v : RecipZ) (recipPt 0) ≤ 2 * (1 / 6 : ℝ) ^ (0 : ℤ)
          rw [zpow_zero]
          linarith [recipZ_dist_le_one (v : RecipZ) (recipPt 0)]
        · exact Metric.mem_closedBall_self (by positivity)
      exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp⟩
  | succ m ih =>
    rintro ⟨k, v⟩ hk
    simp only at hk
    subst hk
    obtain ⟨w, hw, hdist⟩ := near_point (recipLev_max (m : ℤ)) (zpow_pos (by norm_num) _) (v : RecipZ)
    obtain ⟨wq, hwq⟩ := ih ⟨(m : ℤ), ⟨w, hw⟩⟩ rfl
    have hadj : (hypGraph (1 / 6) recipLev).Adj ⟨(m : ℤ), ⟨w, hw⟩⟩ ⟨((m + 1 : ℕ) : ℤ), v⟩ := by
      rw [hypGraph, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl (Or.inr ⟨by show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1; omega, ?_⟩)⟩
      · intro h
        have := congrArg Sigma.fst h
        simp at this
      · intro z hz
        rw [Metric.mem_ball] at hz ⊢
        have e1 : (1 / 6 : ℝ) ^ (((m + 1 : ℕ) : ℤ)) = (1 / 6 : ℝ) ^ m * (1 / 6) := by
          rw [zpow_natCast, pow_succ]
        have e2 : (1 / 6 : ℝ) ^ ((m : ℕ) : ℤ) = (1 / 6 : ℝ) ^ m := zpow_natCast _ _
        simp only at hz ⊢
        rw [e1] at hz
        rw [e2]
        rw [e2] at hdist
        have hpos : (0 : ℝ) < (1 / 6 : ℝ) ^ m := by positivity
        calc dist z w ≤ dist z (v : RecipZ) + dist (v : RecipZ) w := dist_triangle _ _ _
          _ < 2 * ((1 / 6 : ℝ) ^ m * (1 / 6)) + (1 / 6 : ℝ) ^ m := by linarith
          _ ≤ 2 * (1 / 6 : ℝ) ^ m := by linarith
    exact ⟨wq.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega⟩

lemma vol_ge (R : ℝ) (m : ℕ) (hm : (m : ℝ) + 1 ≤ R) : (2 : ℝ) ^ m ≤ vol (1 / 6) recipLev recipBase R := by
  unfold vol
  have hfin := ball_finite R
  let g : Fin (2 ^ m) → Vert recipLev := fun i =>
    ⟨(m : ℤ), ⟨recipPt i, recipLev_seed m ⟨i, by simp, rfl⟩⟩⟩
  have hg : Function.Injective g := by
    intro i j hij
    simp only [g, Sigma.mk.inj_iff, heq_eq_eq, Subtype.mk.injEq, true_and] at hij
    have hv := congrArg Subtype.val hij
    simp only [recipPt] at hv
    rw [one_div, one_div, inv_inj, add_left_inj] at hv
    exact Fin.ext (by exact_mod_cast hv)
  have hsub : Set.range g ⊆ {p : Vert recipLev | (hypGraph (1 / 6) recipLev).Reachable recipBase p ∧
      ((hypGraph (1 / 6) recipLev).dist recipBase p : ℝ) ≤ R} := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨w, hw⟩ := reach_level m (g i) rfl
    refine ⟨w.reachable, ?_⟩
    have := SimpleGraph.dist_le w
    calc (((hypGraph (1 / 6) recipLev).dist recipBase (g i) : ℕ) : ℝ) ≤ (w.length : ℝ) := by
          exact_mod_cast this
      _ ≤ (m : ℝ) + 1 := by exact_mod_cast hw
      _ ≤ R := hm
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_range_of_injective hg, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  exact_mod_cast this

end OMA.Helpers

open OMA.Helpers Filter Topology in
/-- Disproof: for `Z = {0} ∪ {1/(n+1)}` (countable, so `dimH Z = 0`) the ball of radius `R` of the
hyperbolic approximation contains the `2^(⌊R⌋-1)` recipSeed vertices of level `⌊R⌋ - 1`, so the
normalised log-volume stays above `logb 6 2 / 2`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269913.main) := by
  intro h
  have ht := h RecipZ (1 / 6) (by norm_num) (by norm_num) recipLev recipLev_max recipBase
  rw [recipZ_dimH] at ht
  have hLpos : 0 < Real.logb 6 2 := Real.logb_pos (by norm_num) (by norm_num)
  have hev : ∀ᶠ R : ℝ in atTop, ENNReal.ofReal (Real.logb 6 2 / 2) ≤
      ENNReal.ofReal ((1 / R) * Real.logb (1 / (1 / 6)) (OMA.S_mo_269913.vol (1 / 6) recipLev recipBase R)) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR
    apply ENNReal.ofReal_le_ofReal
    have hR0 : 0 < R := by linarith
    have hfl : 4 ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast hR)
    have h1 : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR0.le
    have h2 : R < ⌊R⌋₊ + 1 := Nat.lt_floor_add_one R
    have hmc : ((⌊R⌋₊ - 1 : ℕ) : ℝ) = ⌊R⌋₊ - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hvol := vol_ge R (⌊R⌋₊ - 1) (by rw [hmc]; linarith)
    have hpow : (0 : ℝ) < 2 ^ (⌊R⌋₊ - 1) := by positivity
    have hlog : ((⌊R⌋₊ - 1 : ℕ) : ℝ) * Real.logb 6 2 ≤
        Real.logb 6 (OMA.S_mo_269913.vol (1 / 6) recipLev recipBase R) := by
      rw [← Real.logb_pow]
      exact Real.logb_le_logb_of_le (by norm_num) hpow hvol
    have hmR : R / 2 ≤ ((⌊R⌋₊ - 1 : ℕ) : ℝ) := by rw [hmc]; linarith
    have hfin : Real.logb 6 2 / 2 * R ≤ ((⌊R⌋₊ - 1 : ℕ) : ℝ) * Real.logb 6 2 := by
      calc Real.logb 6 2 / 2 * R = (R / 2) * Real.logb 6 2 := by ring
        _ ≤ ((⌊R⌋₊ - 1 : ℕ) : ℝ) * Real.logb 6 2 := mul_le_mul_of_nonneg_right hmR hLpos.le
    rw [show (1 : ℝ) / (1 / 6) = 6 by norm_num, div_mul_eq_mul_div, one_mul, le_div_iff₀ hR0]
    linarith
  have := ge_of_tendsto ht hev
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  linarith
