import OMAStatements.S_mo_292406
import Mathlib

/-!
Proof for mo-292406. The bound holds point by point. For a point x of S, a pair through x
not containing x would give three distinct collinear points of S, so all pairs contain x
and there are at most 2(|S|-1) of them. For x outside S, the first coordinate determines
the pair: two partners q, q' of p on lines through x make p, q, q' collinear.
-/

namespace OMA.Helpers
open OMA.S_mo_292406

theorem cross292406 (p q q' x : ℝ × ℝ) (hx : x ≠ p) (h1 : collinear p q x) (h2 : collinear p q' x) :
    collinear p q q' := by
  unfold collinear at *
  have hd : x.1 - p.1 ≠ 0 ∨ x.2 - p.2 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx (Prod.ext (by linarith [hc.1]) (by linarith [hc.2]))
  rcases hd with hd | hd
  · apply mul_right_cancel₀ hd
    linear_combination (q'.1 - p.1) * h1 - (q.1 - p.1) * h2
  · apply mul_right_cancel₀ hd
    linear_combination (q'.2 - p.2) * h1 - (q.2 - p.2) * h2

theorem point292406 (S : Finset (ℝ × ℝ))
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬collinear a b c) (x : ℝ × ℝ) :
    (pairsThrough S x).card ≤ if x ∈ S then 2 * (S.card - 1) else S.card := by
  classical
  split_ifs with hx
  · have hsub : pairsThrough S x ⊆ ({x} ×ˢ S.erase x) ∪ (S.erase x ×ˢ {x}) := by
      intro pq hpq
      obtain ⟨p, q⟩ := pq
      simp only [pairsThrough, Finset.mem_filter, Finset.mem_product] at hpq
      obtain ⟨⟨hp, hq⟩, hne, hcol⟩ := hpq
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_erase]
      by_cases hpx : p = x
      · subst hpx; left; exact ⟨rfl, fun h => hne h.symm, hq⟩
      · by_cases hqx : q = x
        · subst hqx; right; exact ⟨⟨hpx, hp⟩, rfl⟩
        · exact absurd hcol (hS p hp q hq x hx hne hpx (fun h => hqx h))
    calc (pairsThrough S x).card ≤ (({x} ×ˢ S.erase x) ∪ (S.erase x ×ˢ {x})).card :=
          Finset.card_le_card hsub
      _ ≤ ({x} ×ˢ S.erase x).card + (S.erase x ×ˢ {x}).card := Finset.card_union_le _ _
      _ = 2 * (S.card - 1) := by
          rw [Finset.card_product, Finset.card_product, Finset.card_singleton,
            Finset.card_erase_of_mem hx]
          ring
  · refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro pq hpq
      simp only [pairsThrough, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hpq
      exact hpq.1.1
    · intro a ha b hb hab
      obtain ⟨p, q⟩ := a
      obtain ⟨p', q'⟩ := b
      simp only [pairsThrough, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at ha hb
      simp only at hab
      subst hab
      obtain ⟨⟨hp, hq⟩, hne, hcol⟩ := ha
      obtain ⟨⟨_, hq'⟩, hne', hcol'⟩ := hb
      have hxp : x ≠ p := fun h => hx (h ▸ hp)
      by_contra hqq
      have hqq' : q ≠ q' := fun h => hqq (by rw [h])
      exact hS p hp q hq q' hq' hne hne' hqq' (cross292406 p q q' x hxp hcol hcol')

end OMA.Helpers

open OMA.Helpers OMA.S_mo_292406 in
theorem OMA.solution : type_of% @OMA.S_mo_292406.main := by
  intro S N hS
  exact Finset.sum_le_sum (fun x _ => point292406 S hS x)
