import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2
import Mathlib

open EuclideanGeometry

namespace OMA.Helpers

/-- Every line with exactly four points of `S` contains three distinct points of `S`,
the first two of which span it. -/
theorem e101tri_key (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ e : S × S × S, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = L ∧ (e.2.2 : ℝ²) ∈ L := by
  obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard⟩ := hL
  have hex : ∃ d, d ∈ (affineSpan ℝ {p, q} : Set ℝ²) ∩ (S : Set ℝ²) ∧ d ≠ p ∧ d ≠ q := by
    by_contra hne
    push_neg at hne
    have hsub : (affineSpan ℝ {p, q} : Set ℝ²) ∩ (S : Set ℝ²) ⊆ {p, q} := by
      intro d hd
      by_cases h1 : d = p
      · exact Or.inl h1
      · exact Or.inr (hne d hd h1)
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hpq] at this
    omega
  obtain ⟨d, ⟨hdL, hdS⟩, hdp, hdq⟩ := hex
  refine ⟨(⟨p, hp⟩, ⟨q, hq⟩, ⟨d, hdS⟩), ?_, ?_, ?_, rfl, hdL⟩
  · intro h; exact hpq (congrArg Subtype.val h)
  · intro h; exact hdp (congrArg Subtype.val h).symm
  · intro h; exact hdq (congrArg Subtype.val h).symm

/-- At least a 1/27 fraction of all 3-colorings give three distinct points the colors 0, 1, 2. -/
theorem e101tri_count {α : Type*} [Fintype α] [DecidableEq α] (a b d : α)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    Fintype.card (α → Fin 3) ≤ 27 * (Finset.univ.filter
      (fun c : α → Fin 3 => c a = 0 ∧ c b = 1 ∧ c d = 2)).card := by
  classical
  let F : (α → Fin 3) → Fin 3 × Fin 3 × Fin 3 := fun c => (c a, c b, c d)
  have h1 : (Finset.univ : Finset (α → Fin 3)).card =
      ∑ v : Fin 3 × Fin 3 × Fin 3, (Finset.univ.filter (fun c => F c = v)).card :=
    Finset.card_eq_sum_card_fiberwise (fun c _ => Finset.mem_univ _)
  have h2 : ∀ v : Fin 3 × Fin 3 × Fin 3, (Finset.univ.filter (fun c => F c = v)).card =
      (Finset.univ.filter (fun c => F c = (0, 1, 2))).card := by
    rintro ⟨v1, v2, v3⟩
    let w : α → Fin 3 := fun x =>
      if x = a then 0 - v1 else if x = b then 1 - v2 else if x = d then 2 - v3 else 0
    have wa : w a = 0 - v1 := by simp [w]
    have wb : w b = 1 - v2 := by simp [w, hab.symm]
    have wd : w d = 2 - v3 := by simp [w, had.symm, hbd.symm]
    apply Finset.card_nbij' (fun c => c + w) (fun c => c - w)
    · intro c hc
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, F,
        Prod.mk.injEq] at hc ⊢
      obtain ⟨e1, e2, e3⟩ := hc
      simp only [Pi.add_apply, wa, wb, wd, e1, e2, e3]
      refine ⟨?_, ?_, ?_⟩ <;> abel
    · intro c hc
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, F,
        Prod.mk.injEq] at hc ⊢
      obtain ⟨e1, e2, e3⟩ := hc
      simp only [Pi.sub_apply, wa, wb, wd, e1, e2, e3]
      refine ⟨?_, ?_, ?_⟩ <;> abel
    · intro c _; simp
    · intro c _; simp
  have h3 : (Finset.univ.filter (fun c => F c = (0, 1, 2))) =
      Finset.univ.filter (fun c : α → Fin 3 => c a = 0 ∧ c b = 1 ∧ c d = 2) := by
    ext c; simp [F]
  rw [← Finset.card_univ, h1, Finset.sum_congr rfl (fun v _ => h2 v), h3]
  simp

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2.H1 := by
  intro δ hδ
  refine ⟨δ / 27, by positivity, 0, ?_⟩
  intro S _ _ hdense
  classical
  have hfin : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
    refine (Set.Finite.image2 (fun p q => affineSpan ℝ {p, q}) S.finite_toSet
      S.finite_toSet).subset ?_
    rintro L ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
    exact ⟨p, hp, q, hq, rfl⟩
  set Lf := hfin.toFinset with hLf
  have hncard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = Lf.card :=
    Set.ncard_eq_toFinset_card _ hfin
  have hk : ∀ L : Lf, ∃ e : S × S × S, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = L.1 ∧ (e.2.2 : ℝ²) ∈ L.1 :=
    fun L => e101tri_key S L.1 (hfin.mem_toFinset.1 L.2)
  choose f hf using hk
  have hcount : ∀ L : Lf, Fintype.card (S → Fin 3) ≤ 27 * (Finset.univ.filter
      (fun c : S → Fin 3 => c (f L).1 = 0 ∧ c (f L).2.1 = 1 ∧ c (f L).2.2 = 2)).card :=
    fun L => e101tri_count _ _ _ (hf L).1 (hf L).2.1 (hf L).2.2.1
  have hsum : ∑ _c : S → Fin 3, Lf.card ≤ ∑ c : S → Fin 3, 27 * (Finset.univ.filter
      (fun L : Lf => c (f L).1 = 0 ∧ c (f L).2.1 = 1 ∧ c (f L).2.2 = 2)).card := by
    calc ∑ _c : S → Fin 3, Lf.card = ∑ _L : Lf, Fintype.card (S → Fin 3) := by
          simp [Finset.sum_const, Finset.card_univ, mul_comm]
      _ ≤ ∑ L : Lf, 27 * (Finset.univ.filter
          (fun c : S → Fin 3 => c (f L).1 = 0 ∧ c (f L).2.1 = 1 ∧ c (f L).2.2 = 2)).card :=
          Finset.sum_le_sum (fun L _ => hcount L)
      _ = _ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          congr 1
          simp only [Finset.card_filter]
          exact Finset.sum_comm
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  set G := Finset.univ.filter
      (fun L : Lf => c (f L).1 = 0 ∧ c (f L).2.1 = 1 ∧ c (f L).2.2 = 2) with hG
  have hinj : Function.Injective f := by
    intro L1 L2 h
    apply Subtype.ext
    rw [← (hf L1).2.2.2.1, ← (hf L2).2.2.2.1, h]
  have hcol : ∀ i : Fin 3, ∀ x ∈ (Finset.univ.filter (fun p : S => c p = i)).image Subtype.val,
      ∃ p : S, c p = i ∧ p.1 = x := by
    intro i x hx
    simpa using hx
  have hmem : ∀ i : Fin 3, ∀ p : S, c p = i →
      p.1 ∈ (Finset.univ.filter (fun p : S => c p = i)).image Subtype.val := by
    intro i p hp
    exact Finset.mem_image.2 ⟨p, by simp [hp], rfl⟩
  have hsubS : ∀ i : Fin 3, (Finset.univ.filter (fun p : S => c p = i)).image Subtype.val ⊆ S := by
    intro i x hx
    obtain ⟨p, _, rfl⟩ := hcol i x hx
    exact p.2
  have hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint
      ((Finset.univ.filter (fun p : S => c p = i)).image Subtype.val)
      ((Finset.univ.filter (fun p : S => c p = j)).image Subtype.val) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨p, hp, rfl⟩ := hcol i x hx1
    obtain ⟨q, hq, hqp⟩ := hcol j _ hx2
    have : q = p := Subtype.ext hqp
    subst this
    exact hij (hp.symm.trans hq)
  refine ⟨_, _, _, hsubS 0, hsubS 1, hsubS 2, hdisj 0 1 (by decide), hdisj 0 2 (by decide),
    hdisj 1 2 (by decide), G.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    have h1 : δ * (S.card : ℝ) ^ 2 ≤ Lf.card := by rw [← hncard]; exact hdense
    have h2 : (Lf.card : ℝ) ≤ 27 * G.card := by
      have : Lf.card ≤ 27 * G.card := hc
      exact_mod_cast this
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    linarith
  · intro e1 he1 e2 he2 heq
    obtain ⟨L1, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he1)
    obtain ⟨L2, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he2)
    simp only at heq
    rw [(hf L1).2.2.2.1, (hf L2).2.2.2.1] at heq
    rw [Subtype.ext heq]
  · intro e he
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 he
    have hg := (Finset.mem_filter.1 hL).2
    refine ⟨hmem 0 _ hg.1, hmem 1 _ hg.2.1, hmem 2 _ hg.2.2, ?_, ?_⟩
    · rw [(hf L).2.2.2.1]; exact hfin.mem_toFinset.1 L.2
    · rw [(hf L).2.2.2.1]; exact (hf L).2.2.2.2
