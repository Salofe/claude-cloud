import OMAStatements.S_arxiv_2501_12055
import Mathlib

namespace OMA.Helpers

open Polynomial OMA.S_arxiv_2501_12055

theorem a2501_adv_add (k o : ℕ) (f g : ℤ[X]) :
    advance k o (f + g) = advance k o f + advance k o g := by
  simp only [advance, derivative_add]; ring

theorem a2501_adv_zero (k o : ℕ) : advance k o 0 = 0 := by
  simp [advance]

theorem a2501_adv_sum (k o : ℕ) (l : List ℤ[X]) :
    advance k o l.sum = (l.map (advance k o)).sum := by
  induction l with
  | nil => simp [a2501_adv_zero]
  | cons a l ih => simp [a2501_adv_add, ih]

theorem a2501_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℤ[X]) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem a2501_choices_weight (p : Walk) (kind : Fin 3) (c : ℕ) (v : Vertex) :
    ((choices p kind c v).map fun q => q.endpoint.weight).sum = (c : ℤ[X]) * v.weight := by
  simp [choices, List.map_map, Function.comp_def, List.sum_replicate, nsmul_eq_mul]

theorem a2501_mem_choices {p q : Walk} {kind : Fin 3} {c : ℕ} {v : Vertex}
    (h : q ∈ choices p kind c v) : q.endpoint = v ∧ 0 < c := by
  simp only [choices, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨rfl, by omega⟩

theorem a2501_ext_degree (k : ℕ) (p q : Walk) (hq : q ∈ extensions k p) :
    q.endpoint.degree = p.endpoint.degree + 1 := by
  simp only [extensions, List.mem_append] at hq
  rcases hq with (hq | hq) | hq <;> obtain ⟨he, hc⟩ := a2501_mem_choices hq <;>
    rw [he] <;> cases hs : p.endpoint.second <;> simp_all [Vertex.degree] <;> omega

theorem a2501_vertex (k : ℕ) (hk : 0 < k) (v : Vertex) :
    (((if v.second then k * (v.pairs + 1) else k * v.pairs + 1 : ℕ) : ℤ[X]) *
        (⟨v.second, v.pairs, v.singles + 1⟩ : Vertex).weight +
      ((2 * k * v.singles : ℕ) : ℤ[X]) * (⟨v.second, v.pairs + 1, v.singles - 1⟩ : Vertex).weight +
      ((if v.second then 1 else k - 1 : ℕ) : ℤ[X]) *
        (⟨!v.second, if v.second then v.pairs + 1 else v.pairs, v.singles⟩ : Vertex).weight) =
      advance k (v.degree + 1) v.weight := by
  obtain ⟨s, p, q⟩ := v
  have hk1 : ((k - 1 : ℕ) : ℤ[X]) = (k : ℤ[X]) - 1 := by
    rw [Nat.cast_sub hk]; simp
  cases s <;> rcases p with _ | p <;> rcases q with _ | q <;>
    simp [Vertex.weight, Vertex.degree, advance, hk1, derivative_mul, derivative_pow] <;> ring

theorem a2501_ext_sum (k : ℕ) (hk : 0 < k) (p : Walk) :
    ((extensions k p).map fun q => q.endpoint.weight).sum =
      advance k (p.endpoint.degree + 1) p.endpoint.weight := by
  rw [← a2501_vertex k hk p.endpoint]
  simp only [extensions, List.map_append, List.sum_append, a2501_choices_weight]

end OMA.Helpers

open OMA.Helpers OMA.S_arxiv_2501_12055 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_12055.main := by
  intro k hk n
  induction n with
  | zero =>
    refine ⟨fun p hp => ?_, ?_⟩
    · simp [walks] at hp; subst hp; rfl
    · simp [walks, eulerian, advance, Vertex.weight]
  | succ n ih =>
    obtain ⟨hdeg, heq⟩ := ih
    refine ⟨fun q hq => ?_, ?_⟩
    · simp only [walks, List.mem_flatMap] at hq
      obtain ⟨p, hp, hq⟩ := hq
      rw [a2501_ext_degree k p q hq, hdeg p hp]
    · rw [show eulerian k (n + 1 + 1) = advance k (n + 1) (eulerian k (n + 1)) from rfl, heq,
        a2501_adv_sum, walks, a2501_sum_flatMap, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p hp
      simp only [Function.comp_apply]
      rw [a2501_ext_sum k hk p, hdeg p hp]
