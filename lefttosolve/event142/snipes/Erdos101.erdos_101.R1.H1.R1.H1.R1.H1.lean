import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1
import Mathlib

open EuclideanGeometry MvPolynomial
open scoped Classical

namespace OMA.Helpers

/-- extension of a coloring of a finset to the whole type -/
noncomputable def e101ext {α : Type*} {W : Finset α} (c : W → Fin 3) (x : α) : Fin 3 :=
  if h : x ∈ W then c ⟨x, h⟩ else 0

lemma e101ext_mem {α : Type*} {W : Finset α} (c : W → Fin 3) {x : α} (h : x ∈ W) :
    e101ext c x = c ⟨x, h⟩ := by
  simp [e101ext, h]

lemma e101_count {α : Type*} (W : Finset α) {p q r : α} (hp : p ∈ W) (hq : q ∈ W) (hr : r ∈ W)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    27 * (Finset.univ.filter (fun c : W → Fin 3 =>
      e101ext c p = 0 ∧ e101ext c q = 1 ∧ e101ext c r = 2)).card = 3 ^ W.card := by
  let t : W → Finset (Fin 3) := fun a =>
    if a.1 = p then {0} else if a.1 = q then {1} else if a.1 = r then {2} else Finset.univ
  have hset : Finset.univ.filter (fun c : W → Fin 3 =>
      e101ext c p = 0 ∧ e101ext c q = 1 ∧ e101ext c r = 2) = Fintype.piFinset t := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      e101ext_mem c hp, e101ext_mem c hq, e101ext_mem c hr]
    constructor
    · rintro ⟨h1, h2, h3⟩ a
      simp only [t]
      split_ifs with ha hb hc
      · have : a = ⟨p, hp⟩ := Subtype.ext ha
        subst this; simp [h1]
      · have : a = ⟨q, hq⟩ := Subtype.ext hb
        subst this; simp [h2]
      · have : a = ⟨r, hr⟩ := Subtype.ext hc
        subst this; simp [h3]
      · simp
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · have := h ⟨p, hp⟩; simpa [t] using this
      · have := h ⟨q, hq⟩; simpa [t, hpq.symm] using this
      · have := h ⟨r, hr⟩; simpa [t, hpr.symm, hqr.symm] using this
  rw [hset, Fintype.card_piFinset]
  let g : W → ℕ := fun a => if a.1 = p ∨ a.1 = q ∨ a.1 = r then 3 else 1
  have hmul : ∀ a, (t a).card * g a = 3 := by
    intro a
    simp only [t, g]
    by_cases ha : a.1 = p
    · simp [ha]
    · by_cases hb : a.1 = q
      · simp [hb, hpq.symm]
      · by_cases hc : a.1 = r
        · simp [hc, hpr.symm, hqr.symm]
        · simp [ha, hb, hc]
  have hg : ∏ a, g a = 27 := by
    have : ∏ a, g a = ∏ a ∈ Finset.univ.filter (fun a : W => a.1 = p ∨ a.1 = q ∨ a.1 = r), 3 := by
      rw [Finset.prod_filter]
    rw [this, Finset.prod_const]
    have hf : Finset.univ.filter (fun a : W => a.1 = p ∨ a.1 = q ∨ a.1 = r) =
        {⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff]
    have hqr' : (⟨q, hq⟩ : W) ≠ ⟨r, hr⟩ := fun h => hqr (congrArg Subtype.val h)
    have hp' : (⟨p, hp⟩ : W) ∉ ({⟨q, hq⟩, ⟨r, hr⟩} : Finset W) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, not_or]
      exact ⟨hpq, hpr⟩
    rw [hf, Finset.card_insert_of_notMem hp', Finset.card_pair hqr']
    norm_num
  have : (∏ a, (t a).card) * ∏ a, g a = 3 ^ W.card := by
    rw [← Finset.prod_mul_distrib]
    simp only [hmul, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [hg] at this
  linarith

/-- averaging over colorings -/
lemma e101_avg {α β : Type*} (W : Finset α) (A : Finset β) (f : β → α × α × α)
    (hf : ∀ L ∈ A, (f L).1 ∈ W ∧ (f L).2.1 ∈ W ∧ (f L).2.2 ∈ W ∧ (f L).1 ≠ (f L).2.1 ∧
      (f L).1 ≠ (f L).2.2 ∧ (f L).2.1 ≠ (f L).2.2) :
    ∃ c : W → Fin 3, A.card ≤ 27 * (A.filter (fun L =>
      e101ext c (f L).1 = 0 ∧ e101ext c (f L).2.1 = 1 ∧ e101ext c (f L).2.2 = 2)).card := by
  have hsum : ∑ c : W → Fin 3, 27 * (A.filter (fun L =>
      e101ext c (f L).1 = 0 ∧ e101ext c (f L).2.1 = 1 ∧ e101ext c (f L).2.2 = 2)).card =
      ∑ c : W → Fin 3, A.card := by
    simp only [Finset.card_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      smul_eq_mul, mul_comm, ← Finset.sum_const_nat (m := 3 ^ W.card) (s := A) (fun _ _ => rfl)]
    apply Finset.sum_congr rfl
    intro L hL
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf L hL
    rw [← Finset.mul_sum, ← Finset.card_filter]
    exact e101_count W h1 h2 h3 h4 h5 h6
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum.ge
  exact ⟨c, hc⟩

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1.H1 := by
  intro τ hτ
  refine ⟨τ / 27, by positivity, 0, ?_⟩
  intro W _ _ A hA hAL _
  have hex : ∀ L ∈ A, ∃ e : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2),
      (e.1 ∈ W ∧ e.2.1 ∈ W ∧ e.2.2 ∈ W ∧ e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) ∧
      e.1 ∈ L ∧ e.2.1 ∈ L ∧ e.2.2 ∈ L := by
    intro L hL
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card.mp (Nat.lt_of_lt_of_le (by norm_num) (hAL L hL).2)
    rw [Finset.mem_filter] at ha hb hc
    exact ⟨(a, b, c), ⟨ha.1, hb.1, hc.1, hab, hac, hbc⟩, ha.2, hb.2, hc.2⟩
  choose! f hf hfL using hex
  have hline : ∀ L ∈ A, line[ℝ, (f L).1, (f L).2.1] = L := by
    intro L hL
    obtain ⟨⟨p, -, q, -, -, hpq⟩, -⟩ := hAL L hL
    obtain ⟨h1, h2, -⟩ := hfL L hL
    have key : ∀ x y, x ∈ L → y ∈ L → x ≠ y → line[ℝ, x, y] = L := by
      intro x y hx hy hxy
      rw [hpq] at hx hy ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy
    exact key _ _ h1 h2 (hf L hL).2.2.2.1
  obtain ⟨c, hc⟩ := e101_avg W A f hf
  set S := A.filter (fun L =>
      e101ext c (f L).1 = 0 ∧ e101ext c (f L).2.1 = 1 ∧ e101ext c (f L).2.2 = 2) with hS
  have hinj : Set.InjOn f (S : Set _) := by
    intro L hL M hM hLM
    have hL' := (Finset.mem_filter.mp hL).1
    have hM' := (Finset.mem_filter.mp hM).1
    rw [← hline L hL', ← hline M hM', hLM]
  refine ⟨W.filter (fun x => e101ext c x = 0), W.filter (fun x => e101ext c x = 1),
    W.filter (fun x => e101ext c x = 2), Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.filter_subset _ _, ?_, ?_, ?_, S.image f, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
  · rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
  · rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
  · rw [Finset.card_image_of_injOn hinj]
    have h27 : (A.card : ℝ) ≤ 27 * (S.card : ℝ) := by exact_mod_cast hc
    nlinarith
  · intro e he
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hLA, h0, h1, h2⟩ := Finset.mem_filter.mp hL
    obtain ⟨w1, w2, w3, -⟩ := hf L hLA
    refine ⟨Finset.mem_filter.mpr ⟨w1, h0⟩, Finset.mem_filter.mpr ⟨w2, h1⟩,
      Finset.mem_filter.mpr ⟨w3, h2⟩, ?_⟩
    rw [hline L hLA]
    exact (hfL L hLA).2.2
  · intro e he e' he' hee
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he')
    have hLA := (Finset.mem_filter.mp hL).1
    have hMA := (Finset.mem_filter.mp hM).1
    simp only at hee
    rw [hline L hLA, hline M hMA] at hee
    rw [hee]
