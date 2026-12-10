import OMAStatements.S_mo_247897

namespace OMA.Helpers
open OMA.S_mo_247897 Finset

def mst247897D : Fin 5 → Fin 5 → ℕ :=
  ![![0, 4, 5, 9, 9], ![4, 0, 5, 9, 9], ![5, 5, 0, 9, 9], ![9, 9, 9, 0, 2], ![9, 9, 9, 2, 0]]

theorem mst247897_metric : ∀ i j, (mst247897D i j = 0 ↔ i = j) ∧
    mst247897D i j = mst247897D j i := by decide

theorem mst247897_ultra : ∀ i j k, mst247897D i k ≤ max (mst247897D i j) (mst247897D j k) := by
  decide

theorem mst247897_tree_le : ∀ a b c x : Fin 5, distinct4 a b c x →
    ∃ p q, tree4 mst247897D a b c x p q ≤ 18 := by decide

theorem mst247897_s_min : ∀ a b c x p q, distinct4 a b c x → ({a, b, c, x} : Finset (Fin 5)) = {0, 1, 2, 3} →
    18 ≤ tree4 mst247897D a b c x p q := by decide

theorem mst247897_t_min : ∀ a b c x p q, distinct4 a b c x → ({a, b, c, x} : Finset (Fin 5)) = {0, 3, 2, 4} →
    16 ≤ tree4 mst247897D a b c x p q := by decide

theorem mst247897_cost_lower {n : ℕ} (d : Fin n → Fin n → ℝ) (δ : ℝ)
    (hδ : ∀ i j, i ≠ j → δ ≤ d i j) (e : Equiv.Perm (Fin n)) (p : Fin n → Fin n)
    (hp : ∀ i : Fin n, i.val ≠ 0 → p i < i) : ((n - 1 : ℕ) : ℝ) * δ ≤ cost d e p := by
  unfold cost
  have h1 : ∀ i : Fin n, (if i.val = 0 then (0 : ℝ) else δ) ≤
      (if i.val = 0 then 0 else d (e i) (e (p i))) := by
    intro i
    by_cases hi : i.val = 0
    · simp [hi]
    · simp only [hi, if_false]
      apply hδ
      intro h
      have h2 := hp i hi
      have hip : i = p i := e.injective h
      rw [← hip] at h2
      exact lt_irrefl _ h2
  calc ((n - 1 : ℕ) : ℝ) * δ = ∑ i : Fin n, (if i.val = 0 then (0 : ℝ) else δ) := by
        cases n with
        | zero => simp
        | succ k =>
          rw [Fin.sum_univ_succ]
          simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => h1 i

theorem mst247897_cost_upper {n : ℕ} (d D : Fin n → Fin n → ℝ) (K : ℝ)
    (hD : ∀ i j, 0 ≤ D i j) (hK : 0 ≤ K) (hdD : ∀ i j, d i j ≤ K * D i j) :
    ∃ p : Fin n → Fin n, (∀ i : Fin n, i.val ≠ 0 → p i < i) ∧
      cost d 1 p ≤ K * (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), D i j) := by
  refine ⟨fun i => ⟨0, i.pos⟩, fun i hi => ?_, ?_⟩
  · show (0 : ℕ) < i.val
    omega
  · unfold cost
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i.val = 0
    · simp only [hi, if_true]
      exact mul_nonneg hK (Finset.sum_nonneg fun j _ => hD i j)
    · simp only [hi, if_false, Equiv.Perm.coe_one, id]
      have hmem : (⟨0, i.pos⟩ : Fin n) ∈ univ.filter (· < i) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        show (0 : ℕ) < i.val
        omega
      calc d i ⟨0, i.pos⟩ ≤ K * D i ⟨0, i.pos⟩ := hdD _ _
        _ ≤ K * ∑ j ∈ univ.filter (· < i), D i j :=
          mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hD i j) hmem) hK

end OMA.Helpers

open OMA.S_mo_247897 OMA.Helpers Finset in
theorem OMA.solution : type_of% @OMA.S_mo_247897.main := by
  refine ⟨?_, ?_⟩
  · intro n d D K δ m hD _ hdD hK hδ ⟨e, p, hp, hm⟩ hmin
    refine ⟨hm ▸ mst247897_cost_lower d δ hδ e p hp, ?_⟩
    obtain ⟨p', hp', hc⟩ := mst247897_cost_upper d D K hD hK hdD
    exact (hmin 1 p' hp').trans hc
  · refine ⟨mst247897D, mst247897_metric, mst247897_ultra, {0, 1, 2, 3}, {0, 3, 2, 4}, 18, 16,
      ⟨⟨0, 1, 2, 3, 0, 0, by decide, rfl, by decide⟩, mst247897_s_min⟩,
      ⟨⟨0, 3, 2, 4, 0, 1, by decide, rfl, by decide⟩, mst247897_t_min⟩, by norm_num, ?_,
      0, 1, 2, 3, 0, 3, 2, 4, by decide, by decide, rfl, rfl, by decide, by decide⟩
    rintro u h ⟨⟨a, b, c, x, p, q, hd, hs, ht⟩, hmin⟩
    obtain ⟨p', q', hpq⟩ := mst247897_tree_le a b c x hd
    exact (hmin a b c x p' q' hd hs).trans hpq
