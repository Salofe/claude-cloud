import OMAStatements.S_mo_422308



namespace OMA.Helpers
open OMA.S_mo_422308

theorem fusion422308_three {I : Type} [Fintype I] [DecidableEq I] (F : FusionData I)
    (d : ℝ) (hd : FPDim F = 2 + d) (hd2 : d * d = 1 + d) (i j : I)
    (hiu : i ≠ F.unit) (hju : j ≠ F.unit) (hij : i ≠ j) :
    ∀ k, k = F.unit ∨ k = i ∨ k = j := by
  intro k
  by_contra hk
  simp only [not_or] at hk
  have hd1 : d < 2 := by nlinarith
  have hsub : ({F.unit, i, j, k} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun x => F.dim x ^ 2) (fun x _ _ => sq_nonneg _)
  rw [Finset.sum_insert (by simp [Ne.symm hiu, Ne.symm hju, Ne.symm hk.1]),
    Finset.sum_insert (by simp [hij, Ne.symm hk.2.1]),
    Finset.sum_pair (Ne.symm hk.2.2)] at hle
  have h1 := F.dim_ge_one i
  have h2 := F.dim_ge_one j
  have h3 := F.dim_ge_one k
  have hu := F.dim_unit
  unfold FPDim at hd
  rw [hd] at hle
  rw [hu] at hle
  nlinarith

theorem fusion422308_univ {I : Type} [Fintype I] [DecidableEq I] (F : FusionData I) (i j : I)
    (hiu : i ≠ F.unit) (hju : j ≠ F.unit) (hij : i ≠ j)
    (hall : ∀ k, k = F.unit ∨ k = i ∨ k = j) (f : I → ℝ) :
    ∑ k, f k = f F.unit + f i + f j := by
  have hU : (Finset.univ : Finset I) = {F.unit, i, j} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hall k
  rw [hU, Finset.sum_insert (by simp [Ne.symm hiu, Ne.symm hju]), Finset.sum_pair hij]
  ring

end OMA.Helpers

open OMA.S_mo_422308 in
theorem OMA.solution : type_of% @OMA.S_mo_422308.main := by
  intro C hCu hC0 hC1 I _ _ F hFP
  set d := C.dim true with hdef
  have hCd : d * d = 1 + d := by
    have h := C.dim_mul true true
    rw [Fintype.sum_bool, hC0, hC1] at h
    have hf : C.dim false = 1 := by rw [← hCu]; exact C.dim_unit
    rw [hf] at h
    push_cast at h
    linarith
  have hCfp : FPDim C = 2 + d := by
    unfold FPDim
    rw [Fintype.sum_bool]
    have hf : C.dim false = 1 := by rw [← hCu]; exact C.dim_unit
    rw [hf]
    nlinarith
  have hFd : FPDim F = 2 + d := hFP.trans hCfp
  have hdge : 1 ≤ d := C.dim_ge_one true
  have hdlt : d < 2 := by nlinarith
  intro S hu _ hcl
  by_contra hns
  simp only [not_or] at hns
  obtain ⟨i, hiS, hiu⟩ : ∃ i ∈ S, i ≠ F.unit := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    apply hns.1
    ext k
    simp only [Finset.mem_singleton]
    exact ⟨fun hk => h k hk, fun hk => hk ▸ hu⟩
  obtain ⟨j, hjS⟩ : ∃ j, j ∉ S := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hns.2 (Finset.eq_univ_iff_forall.mpr h)
  have hju : j ≠ F.unit := fun h => hjS (h ▸ hu)
  have hij : i ≠ j := fun h => hjS (h ▸ hiS)
  have hall := OMA.Helpers.fusion422308_three F d hFd hCd i j hiu hju hij
  have hsum := OMA.Helpers.fusion422308_univ F i j hiu hju hij hall
  have hfp := hFd
  unfold FPDim at hfp
  rw [hsum, F.dim_unit] at hfp
  have hii := F.dim_mul i i
  rw [hsum, F.dim_unit] at hii
  have hjj := F.dim_mul j j
  rw [hsum, F.dim_unit] at hjj
  have hmij : F.mul i i j = 0 := by
    by_contra h
    exact hjS (hcl i hiS i hiS j (Nat.pos_of_ne_zero h))
  rw [hmij] at hii
  have h1 := F.dim_ge_one i
  have h2 := F.dim_ge_one j
  -- i ⊗ i has a single simple summand inside S
  have hA : F.mul i i F.unit + F.mul i i i ≤ 1 := by
    have : (F.mul i i F.unit : ℝ) + F.mul i i i < 2 := by
      have : (F.mul i i i : ℝ) ≤ F.mul i i i * F.dim i := by
        nlinarith [(Nat.cast_nonneg (F.mul i i i) : (0:ℝ) ≤ _)]
      push_cast at hii
      nlinarith
    have h2 : ((F.mul i i F.unit + F.mul i i i : ℕ) : ℝ) < 2 := by push_cast; linarith
    have h3 : F.mul i i F.unit + F.mul i i i < 2 := by exact_mod_cast h2
    omega
  have hdi : F.dim i = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (le_trans (Nat.le_add_right _ _) hA) with h0 | h0 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (le_trans (Nat.le_add_left _ _) hA) with h1' | h1' <;>
      simp [h0, h1'] at hii hA <;> nlinarith
  rw [hdi] at hfp hjj
  have hB : F.mul j j F.unit + F.mul j j i + F.mul j j j ≤ 1 := by
    have : (F.mul j j j : ℝ) ≤ F.mul j j j * F.dim j := by
      nlinarith [(Nat.cast_nonneg (F.mul j j j) : (0:ℝ) ≤ _)]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast (show ((F.mul j j F.unit + F.mul j j i + F.mul j j j : ℕ) : ℝ) < 2 by push_cast; nlinarith))
  have e0 := le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hB
  have e1 := le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hB
  have e2 := le_trans (Nat.le_add_left _ _) hB
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp e0 with a | a <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp e1 with b | b <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp e2 with c | c <;>
    simp [a, b, c] at hjj hB <;> nlinarith
