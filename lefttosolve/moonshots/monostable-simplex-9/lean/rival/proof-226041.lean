import Mathlib

/-!
Shared interface for the Lean proof that no monostable simplex exists in dimension nine.
Statement definitions (`centroid`, `StableFacet`) are copied verbatim from statement.lean.
Three parts (A geometry, B relabelling, C certificates); here part A is the finished PartA.lean.
-/

namespace OMA.Physics.MonostableSimplexNine

noncomputable def centroid (v : Fin 10 → Fin 9 → ℝ) : Fin 9 → ℝ :=
  fun c => (∑ l, v l c) / 10

def StableFacet (v : Fin 10 → Fin 9 → ℝ) (i : Fin 10) : Prop :=
  ∃ w : Fin 10 → ℝ, w i = 0 ∧ (∀ j, j ≠ i → 0 < w j) ∧ ∑ j, w j = 1 ∧
    ∀ j k, j ≠ i → k ≠ i →
      ∑ c, (centroid v c - ∑ l, w l * v l c) * (v j c - v k c) = 0

/-- Inner product on `Fin 9 → ℝ`, written out. -/
def dot (x y : Fin 9 → ℝ) : ℝ := ∑ c, x c * y c

/-! ### Preorder patterns (shared by parts B and C)

A rooted tree on positions `0..n` listed in depth-first preorder is stored as a list of length `n`, newest
position first: `parentOf p k` is the parent position of position `k` (for `1 ≤ k ≤ n`). -/

/-- Parent position of position `k` (`1 ≤ k ≤ p.length`). -/
def parentOf (p : List ℕ) (k : ℕ) : ℕ := p.getD (p.length - k) 0

/-- Ancestors-or-self of position `k`, with fuel. -/
def ancAux (p : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | fuel + 1, k => if k = 0 then [0] else k :: ancAux p fuel (parentOf p k)

/-- Ancestors-or-self of the last position. A new position may be attached to any of them. -/
def anc (p : List ℕ) : List ℕ := ancAux p p.length p.length

/-- All preorder patterns with `n + 1` positions. -/
def gen : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (gen n).flatMap (fun p => (anc p).map (fun a => a :: p))

theorem gen_nine_length : (gen 9).length = 4862 := by decide +kernel

/-! ### Part A (geometry), copied from PartA.lean -/
theorem ms9A_dot_comm (x y : Fin 9 → ℝ) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl (fun c _ => mul_comm _ _)

theorem ms9A_sum_dot (g : Fin 10 → Fin 9 → ℝ) (hsum : ∀ c, ∑ i, g i c = 0) (y : Fin 9 → ℝ) :
    ∑ l, dot (g l) y = 0 := by
  unfold dot
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro c _
  rw [← Finset.sum_mul, hsum c, zero_mul]

theorem ms9A_stable (v g : Fin 10 → Fin 9 → ℝ) (hsum : ∀ c, ∑ i, g i c = 0)
    (hrep : ∀ y : Fin 9 → ℝ, ∀ c', ∑ l, (∑ c, g l c * y c) * v l c' = y c')
    (hval : ∀ i j k, j ≠ i → k ≠ i → ∑ c, g i c * (v j c - v k c) = 0)
    (i : Fin 10) (h : ∀ j, j ≠ i → dot (g i) (g j) < dot (g i) (g i)) : StableFacet v i := by
  set D := dot (g i) (g i) with hD
  have hS := ms9A_sum_dot g hsum (g i)
  have hle : ∀ l, dot (g l) (g i) ≤ D := by
    intro l
    by_cases hl : l = i
    · subst hl; exact le_rfl
    · rw [ms9A_dot_comm]; exact (h l hl).le
  have hDpos : 0 < D := by
    have hlt : ∑ l, dot (g l) (g i) < ∑ _l : Fin 10, D := by
      apply Finset.sum_lt_sum (fun l _ => hle l)
      refine ⟨if i = 0 then 1 else 0, Finset.mem_univ _, ?_⟩
      have hne : (if i = 0 then (1 : Fin 10) else 0) ≠ i := by
        split_ifs with h0
        · rw [h0]; decide
        · exact Ne.symm h0
      rw [ms9A_dot_comm]; exact h _ hne
    rw [hS] at hlt
    simp at hlt
    linarith
  have hD0 : D ≠ 0 := hDpos.ne'
  refine ⟨fun l => (1 - dot (g l) (g i) / D) / 10, ?_, ?_, ?_, ?_⟩
  · simp only
    rw [← hD, div_self hD0]; ring
  · intro j hj
    simp only
    have : dot (g j) (g i) / D < 1 := by
      rw [div_lt_one hDpos, ms9A_dot_comm]; exact h j hj
    linarith
  · simp only
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, hS]
    simp
  · intro j k hj hk
    have hpt : ∀ c, centroid v c - ∑ l, (1 - dot (g l) (g i) / D) / 10 * v l c
        = (1 / (10 * D)) * g i c := by
      intro c
      have hr := hrep (g i) c
      unfold centroid
      have e1 : ∑ l, (1 - dot (g l) (g i) / D) / 10 * v l c
          = (∑ l, v l c) / 10 - (∑ l, dot (g l) (g i) * v l c) / (10 * D) := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro l _
        field_simp
      rw [e1]
      unfold dot
      rw [hr]
      ring
    simp_rw [hpt, mul_assoc, ← Finset.mul_sum, hval i j k hj hk, mul_zero]

theorem exists_gradients (v : Fin 10 → Fin 9 → ℝ) (hv : AffineIndependent ℝ v) :
    ∃ g : Fin 10 → Fin 9 → ℝ, (∀ c, ∑ i, g i c = 0) ∧ (∀ i j, i ≠ j → g i ≠ g j) ∧
      ∀ i, ¬ StableFacet v i → ∃ j, j ≠ i ∧ dot (g i) (g i) ≤ dot (g i) (g j) := by
  have htot : affineSpan ℝ (Set.range v) = ⊤ := by
    rw [hv.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  let b : AffineBasis (Fin 10) ℝ (Fin 9 → ℝ) := ⟨v, hv, htot⟩
  have hb : ∀ j, b j = v j := fun j => rfl
  let g : Fin 10 → Fin 9 → ℝ := fun i c => (b.coord i).linear (fun j => if c = j then 1 else 0)
  have hlin : ∀ i (x : Fin 9 → ℝ), (b.coord i).linear x = ∑ c, g i c * x c := by
    intro i x
    conv_lhs => rw [pi_eq_sum_univ x]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [map_smul, smul_eq_mul, mul_comm]
  have hlin0 : ∀ i (x : Fin 9 → ℝ), (b.coord i).linear x = b.coord i x - b.coord i 0 := by
    intro i x
    have h1 := (b.coord i).linearMap_vsub x 0
    simpa using h1
  have hdiff : ∀ i j k, ∑ c, g i c * (v j c - v k c) = b.coord i (v j) - b.coord i (v k) := by
    intro i j k
    have h1 := (b.coord i).linearMap_vsub (v j) (v k)
    rw [vsub_eq_sub, vsub_eq_sub, hlin] at h1
    simpa using h1
  have hco : ∀ i j, b.coord i (v j) = if i = j then 1 else 0 := by
    intro i j
    rw [← hb j, b.coord_apply]
  have hsum : ∀ c, ∑ i, g i c = 0 := by
    intro c
    have : ∀ i, g i c = b.coord i (fun j => if c = j then 1 else 0) - b.coord i 0 :=
      fun i => hlin0 i _
    simp_rw [this]
    rw [Finset.sum_sub_distrib, b.sum_coord_apply_eq_one, b.sum_coord_apply_eq_one, sub_self]
  have hrep : ∀ y : Fin 9 → ℝ, ∀ c', ∑ l, (∑ c, g l c * y c) * v l c' = y c' := by
    intro y c'
    have e : ∀ l, ∑ c, g l c * y c = b.coord l y - b.coord l 0 := by
      intro l
      rw [← hlin, hlin0]
    simp_rw [e, sub_mul]
    rw [Finset.sum_sub_distrib]
    have h1 := congrFun (b.linear_combination_coord_eq_self y) c'
    have h2 := congrFun (b.linear_combination_coord_eq_self 0) c'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb] at h1 h2
    rw [h1, h2]
    simp
  have hval : ∀ i j k, j ≠ i → k ≠ i → ∑ c, g i c * (v j c - v k c) = 0 := by
    intro i j k hj hk
    rw [hdiff, hco, hco, if_neg (Ne.symm hj), if_neg (Ne.symm hk), sub_self]
  refine ⟨g, hsum, ?_, ?_⟩
  · intro i j hij hg
    have h1 := hdiff i i j
    have h2 := hdiff j i j
    rw [hco, hco, if_pos rfl, if_neg hij] at h1
    rw [hco, hco, if_neg (Ne.symm hij), if_pos rfl] at h2
    rw [hg] at h1
    rw [h1] at h2
    norm_num at h2
  · intro i hns
    by_contra hc
    push Not at hc
    exact hns (ms9A_stable v g hsum hrep hval i hc)

-- MS9-PART-B-BEGIN (replace from here to MS9-PART-B-END by the ms9B_ helpers and the proof of exists_preorder from the final PartB.lean, without its shared definitions)
/-! ### Part B (relabelling into a preorder pattern) -/
theorem exists_preorder (f : Fin 10 → Fin 10) (r : Fin 10) (ν : Fin 10 → ℝ)
    (hf : ∀ i, i ≠ r → ν i < ν (f i)) :
    ∃ (e : Fin 10 ≃ Fin 10) (p : List ℕ), p ∈ gen 9 ∧ e 0 = r ∧
      ∀ m : Fin 10, m ≠ 0 → ((e.symm (f (e m)) : Fin 10) : ℕ) = parentOf p m := by
  sorry
-- MS9-PART-B-END

-- MS9-PART-C-BEGIN (replace from here to MS9-PART-C-END by the ms9C_ helpers and the proof of pattern_impossible from the final PartC.lean, without its shared definitions)
/-! ### Part C (certificates) -/
theorem pattern_impossible (p : List ℕ) (hp : p ∈ gen 9) (x : Fin 10 → Fin 9 → ℝ)
    (hsum : ∀ c, ∑ m, x m c = 0) (hne : ∃ m, x m ≠ 0)
    (h : ∀ m : Fin 10, m ≠ 0 →
      ∃ q : Fin 10, (q : ℕ) = parentOf p m ∧ dot (x m) (x m) ≤ dot (x m) (x q)) : False := by
  sorry
-- MS9-PART-C-END

/-! ### Assembly -/
theorem dot_sub_self (a b : Fin 9 → ℝ) :
    dot (a - b) (a - b) = dot a a - 2 * dot a b + dot b b := by
  unfold dot
  simp only [Pi.sub_apply, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun c _ => by ring)

theorem dot_lt_of_le {a b : Fin 9 → ℝ} (h : dot a a ≤ dot a b) (hab : a ≠ b) : dot a a < dot b b := by
  have hpos : 0 < dot (a - b) (a - b) := by
    have hne : ∃ c, a c - b c ≠ 0 := by
      by_contra hcon
      exact hab (funext fun c => sub_eq_zero.mp (not_not.mp (not_exists.mp hcon c)))
    obtain ⟨c0, hc0⟩ := hne
    unfold dot
    calc (0:ℝ) < (a c0 - b c0) * (a c0 - b c0) := mul_self_pos.mpr hc0
      _ ≤ ∑ c, (a - b) c * (a - b) c :=
        Finset.single_le_sum (f := fun c => (a - b) c * (a - b) c)
          (fun c _ => mul_self_nonneg _) (Finset.mem_univ c0)
  rw [dot_sub_self] at hpos
  linarith

theorem no_falling_tree (g : Fin 10 → Fin 9 → ℝ) (hsum : ∀ c, ∑ i, g i c = 0)
    (hinj : ∀ i j, i ≠ j → g i ≠ g j) (r : Fin 10)
    (h : ∀ i, i ≠ r → ∃ j, j ≠ i ∧ dot (g i) (g i) ≤ dot (g i) (g j)) : False := by
  classical
  let f : Fin 10 → Fin 10 := fun i => if hi : i = r then r else Classical.choose (h i hi)
  have hfspec : ∀ i, i ≠ r → f i ≠ i ∧ dot (g i) (g i) ≤ dot (g i) (g (f i)) := by
    intro i hi
    have hs := Classical.choose_spec (h i hi)
    simp only [f, dif_neg hi]
    exact hs
  have hf : ∀ i, i ≠ r → dot (g i) (g i) < dot (g (f i)) (g (f i)) := by
    intro i hi
    exact dot_lt_of_le (hfspec i hi).2 (hinj i (f i) (Ne.symm (hfspec i hi).1))
  obtain ⟨e, p, hp, he0, hpar⟩ := exists_preorder f r (fun i => dot (g i) (g i)) hf
  refine pattern_impossible p hp (fun m => g (e m)) ?_ ?_ ?_
  · intro c
    rw [← hsum c]
    exact Equiv.sum_comp e (fun i => g i c)
  · by_contra hcon
    have h0 : g (e 0) = 0 := not_not.mp (not_exists.mp hcon 0)
    have h1 : g (e 1) = 0 := not_not.mp (not_exists.mp hcon 1)
    have hne : e 0 ≠ e 1 := fun heq => absurd (e.injective heq) (by decide)
    exact hinj (e 0) (e 1) hne (h0.trans h1.symm)
  · intro m hm
    have hem : e m ≠ r := by
      intro heq
      apply hm
      apply e.injective
      rw [heq, he0]
    refine ⟨e.symm (f (e m)), hpar m hm, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact (hfspec (e m) hem).2

theorem not_main :
    ¬ ∃ v : Fin 10 → Fin 9 → ℝ, AffineIndependent ℝ v ∧ ∃! i, StableFacet v i := by
  rintro ⟨v, hv, r, -, hr⟩
  obtain ⟨g, hsum, hinj, hg⟩ := exists_gradients v hv
  exact no_falling_tree g hsum hinj r (fun i hi => hg i (fun hs => hi (hr i hs)))

/-- Bridge core: an affinely independent simplex all of whose stable facets equal `r` is impossible. -/
theorem ms9R_no_unique (v : Fin 10 → Fin 9 → ℝ) (hv : AffineIndependent ℝ v) (r : Fin 10)
    (hr : ∀ i, StableFacet v i → i = r) : False := by
  obtain ⟨g, hsum, hinj, hg⟩ := exists_gradients v hv
  exact no_falling_tree g hsum hinj r (fun i hi => hg i (fun hs => hi (hr i hs)))

end OMA.Physics.MonostableSimplexNine

-- MS9-RIVAL-STATEMENT (copied verbatim from the statement file, without its theorem main)
/-!
Formal statement of the nine-dimensional homogeneous monostable simplex problem.
The ten vertices have equal mass. Barycentric gradients encode the affine
coordinates relative to the vertices; the dot product below is Euclidean.
The stability predicate uses strict positivity, excluding a projection onto
an edge or another proper subface of the facet.
-/

namespace OMA.Physics.monostable_homogeneous_simplex_dimension_nine

open Finset

/-- Euclidean dot product in coordinates. -/
def dot (x y : Fin 9 → ℝ) : ℝ := ∑ k, x k * y k

/-- The gradients of the ten affine barycentric coordinate functions.
For affinely independent vertices these exist uniquely. The first condition
records that their sum is zero, since the sum of the coordinates is one. -/
def BarycentricGradients (v u : Fin 10 → Fin 9 → ℝ) : Prop :=
  (∀ k : Fin 9, ∑ i : Fin 10, u i k = 0) ∧
  ∀ i j k : Fin 10,
    dot (u i) (fun a => v j a - v k a) =
      (if i = j then 1 else 0) - (if i = k then 1 else 0)

/-- Facet opposite vertex i is stable. For the centroid G, its projection
onto the facet hyperplane is G - u_i / (10 * dot u_i u_i).
The j-th barycentric coordinate at this projection equals
(1 - dot u_i u_j / dot u_i u_i) / 10. All nine other coordinates
must be strictly positive for the projection to lie in the relative interior.
-/
def StableFacet (u : Fin 10 → Fin 9 → ℝ) (i : Fin 10) : Prop :=
  ∀ j : Fin 10, j ≠ i → dot (u i) (u j) < dot (u i) (u i)


/-! ### Bridge to the statement (no rooted tree of Gram inequalities on the gradients `u`) -/

theorem ms9R_dot_eq (x y : Fin 9 → ℝ) : OMA.Physics.MonostableSimplexNine.dot x y = dot x y := rfl

theorem ms9R_inj (v u : Fin 10 → Fin 9 → ℝ) (hB : BarycentricGradients v u) :
    ∀ i j, i ≠ j → u i ≠ u j := by
  intro i j hij hu
  have h1 := hB.2 i i j
  have h2 := hB.2 j i j
  rw [if_pos rfl, if_neg hij, hu] at h1
  rw [if_neg (Ne.symm hij), if_pos rfl] at h2
  rw [h1] at h2
  norm_num at h2

theorem disproof : ¬ ∃ (v u : Fin 10 → Fin 9 → ℝ),
      AffineIndependent ℝ v ∧ BarycentricGradients v u ∧
      ∃! i : Fin 10, StableFacet u i := by
  rintro ⟨v, u, -, hB, r, -, hr⟩
  refine OMA.Physics.MonostableSimplexNine.no_falling_tree u hB.1 (ms9R_inj v u hB) r
    (fun i hi => ?_)
  have hns : ¬ StableFacet u i := fun hs => hi (hr i hs)
  unfold StableFacet at hns
  push Not at hns
  obtain ⟨j, hj, hle⟩ := hns
  exact ⟨j, hj, by rw [ms9R_dot_eq, ms9R_dot_eq]; exact hle⟩

end OMA.Physics.monostable_homogeneous_simplex_dimension_nine
