import OMAStatements.S_mo_328417

/-!
Proof of the three claims of the statement for MathOverflow 328417.

1. The counterexample to Lemma 3.7 (n = 12, m = 3, l = 1, delta = 1/2, I = [0, 8],
   J = the even numbers in [0, 12]) is checked directly. The greedy starts are 0, 4, 8, and every
   block of length 4 holds exactly 2 even numbers. J has no two elements at distance 1, so for
   every subset J' of J the set of left ends of such pairs is empty. That set therefore contains
   neither the nonempty set U nor the positive bound (1 - 1/2 - 1/3) * 9.
2. With 0 < delta < 1 the difference of the two sides is
   delta / (1 - delta) * (x - (1 - delta) |I1|), which gives the inequality and the equality case.
3. A witness for the strict inequality: n = m = 1, delta = 1/2, I1 = {0}, I2 = {}, J1 = {0, 1},
   J2 = {}. Then x = 2 and 1 - 2 < 1/2.
-/

namespace OMA.Helpers

open OMA.S_mo_328417

theorem mo328417_greedy_I :
    greedyStarts 3 (Finset.Icc (0 : ℤ) 8).card (Finset.Icc 0 8) = {0, 4, 8} := by
  decide

theorem mo328417_greedy_one :
    greedyStarts 1 ({0} : Finset ℤ).card {0} = {0} := by
  decide

theorem mo328417_part1 : lemma37Counterexample := by
  unfold lemma37Counterexample
  dsimp only
  rw [mo328417_greedy_I]
  have hJJ : ({0, 2, 4, 6, 8, 10, 12} : Finset ℤ) ∩
      ({0, 2, 4, 6, 8, 10, 12} : Finset ℤ).image (fun x => x - 1) = ∅ := by decide
  have hU : (({0, 4, 8} : Finset ℤ).biUnion fun i =>
      ({0, 2, 4, 6, 8, 10, 12} : Finset ℤ) ∩ Finset.Icc i (i + 3 - 1)) =
      {0, 2, 4, 6, 8, 10} := by decide
  have hblk : ∀ i ∈ Finset.Icc (0 : ℤ) 8,
      (Finset.Icc i (i + 3) ∩ ({0, 2, 4, 6, 8, 10, 12} : Finset ℤ)).card = 2 := by decide
  refine ⟨by norm_num, by norm_num, by decide, by decide, rfl, by decide, by decide,
    by decide, ?_, hU, hJJ, ?_, ?_⟩
  · intro i hi
    refine ⟨hblk i hi, ?_⟩
    rw [hblk i hi]
    norm_num
  · have hc : (Finset.Icc (0 : ℤ) 8).card = 9 := by decide
    rw [hc]
    norm_num
  · intro J' hJ'
    have hsub : J' ∩ J'.image (fun x => x - 1) ⊆
        ({0, 2, 4, 6, 8, 10, 12} : Finset ℤ) ∩
          ({0, 2, 4, 6, 8, 10, 12} : Finset ℤ).image (fun x => x - 1) :=
      Finset.inter_subset_inter hJ' (Finset.image_subset_image hJ')
    have hA : J' ∩ J'.image (fun x => x - 1) = ∅ := by
      rw [hJJ] at hsub
      exact Finset.subset_empty.mp hsub
    refine ⟨hsub, ?_, ?_⟩
    · rw [hU, hA]
      intro h
      have h0 : (0 : ℤ) ∈ (∅ : Finset ℤ) := h (by decide)
      simp at h0
    · rw [hA]
      have hc : (Finset.Icc (0 : ℤ) 8).card = 9 := by decide
      rw [hc]
      norm_num

theorem mo328417_part2 (n m : ℤ) (δ : ℝ) (I₁ I₂ J₁ J₂ : Finset ℤ)
    (h : lemma38Hypotheses n m δ I₁ I₂ J₁ J₂) (x a b : ℝ)
    (hL : (1 - δ) * a ≤ x) :
    (a + b) - δ / (1 - δ) * x ≤ (a + b) - δ * a ∧
      ((a + b) - δ * a ≤ (a + b) - δ / (1 - δ) * x ↔ x = (1 - δ) * a) := by
  obtain ⟨-, -, hδ0, hδ1, -⟩ := h
  have h1 : (0 : ℝ) < 1 - δ := by linarith
  have hc : 0 < δ / (1 - δ) := div_pos hδ0 h1
  have key : δ / (1 - δ) * x - δ * a = δ / (1 - δ) * (x - (1 - δ) * a) := by
    field_simp
  have hnn : 0 ≤ x - (1 - δ) * a := by linarith
  refine ⟨?_, ?_⟩
  · have := mul_nonneg hc.le hnn
    linarith
  · constructor
    · intro hle
      have h2 : δ / (1 - δ) * (x - (1 - δ) * a) ≤ 0 := by linarith
      have h3 : x - (1 - δ) * a ≤ 0 := by
        by_contra hneg
        have := mul_pos hc (lt_of_not_ge hneg)
        linarith
      linarith
    · intro hx
      have h4 : δ / (1 - δ) * x - δ * a = 0 := by
        rw [key, hx]
        ring
      linarith

theorem mo328417_greedyPoints :
    greedyPoints 1 ({0} : Finset ℤ) {0, 1} = {0, 1} := by
  unfold greedyPoints
  rw [mo328417_greedy_one]
  decide

theorem mo328417_part3 :
    ∃ (n m : ℤ) (δ : ℝ) (I₁ I₂ J₁ J₂ : Finset ℤ),
      lemma38Hypotheses n m δ I₁ I₂ J₁ J₂ ∧
      let J₁' := greedyPoints m I₁ J₁
      let x : ℝ := J₁'.card
      let total := (I₁.card : ℝ) + (I₂.card : ℝ)
      (1 - δ) * (I₁.card : ℝ) ≤ x ∧
      total - (δ / (1 - δ)) * x < (1 - δ) * total := by
  refine ⟨1, 1, 1 / 2, {0}, ∅, {0, 1}, ∅, ?_, ?_⟩
  · unfold lemma38Hypotheses
    dsimp only
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide,
      by decide, by decide, by decide, ?_, ?_⟩
    · intro i hi
      have hi' : i = 0 := Finset.mem_singleton.mp hi
      subst hi'
      have hc : (Finset.Icc (0 : ℤ) (0 + 1) ∩ ({0, 1} : Finset ℤ)).card = 2 := by decide
      rw [hc]
      norm_num
    · intro i hi
      simp at hi
  · dsimp only
    rw [mo328417_greedyPoints]
    have hc : ({0, 1} : Finset ℤ).card = 2 := by decide
    rw [hc]
    norm_num

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_328417.main :=
  ⟨OMA.Helpers.mo328417_part1,
    fun n m δ I₁ I₂ J₁ J₂ h hL =>
      OMA.Helpers.mo328417_part2 n m δ I₁ I₂ J₁ J₂ h _ _ _ hL,
    OMA.Helpers.mo328417_part3⟩
