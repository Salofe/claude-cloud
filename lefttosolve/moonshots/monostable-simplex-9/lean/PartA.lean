import Mathlib

namespace OMA.Physics.MonostableSimplexNine

noncomputable def centroid (v : Fin 10 → Fin 9 → ℝ) : Fin 9 → ℝ :=
  fun c => (∑ l, v l c) / 10

def StableFacet (v : Fin 10 → Fin 9 → ℝ) (i : Fin 10) : Prop :=
  ∃ w : Fin 10 → ℝ, w i = 0 ∧ (∀ j, j ≠ i → 0 < w j) ∧ ∑ j, w j = 1 ∧
    ∀ j k, j ≠ i → k ≠ i →
      ∑ c, (centroid v c - ∑ l, w l * v l c) * (v j c - v k c) = 0

def dot (x y : Fin 9 → ℝ) : ℝ := ∑ c, x c * y c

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

end OMA.Physics.MonostableSimplexNine
