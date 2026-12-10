import OMAStatements.S_mo_466406

open OMA.S_mo_466406

namespace OMA.Helpers

noncomputable def qsym466406_d {X : Type} (G : SimpleGraph X) (a b : X) : ℝ := by
  classical
  exact if a = b then 0 else if G.Adj a b then 1 else 2

theorem qsym466406_d_le {X : Type} (G : SimpleGraph X) (a b : X) : qsym466406_d G a b ≤ 2 := by
  unfold qsym466406_d; split_ifs <;> norm_num

theorem qsym466406_d_ge {X : Type} (G : SimpleGraph X) (a b : X) (h : a ≠ b) :
    1 ≤ qsym466406_d G a b := by
  unfold qsym466406_d; split_ifs with h1
  · exact absurd h1 h
  · norm_num
  · norm_num

noncomputable def qsym466406_metric {X : Type} (G : SimpleGraph X) : MetricSpace X where
  dist := qsym466406_d G
  dist_self a := by unfold qsym466406_d; simp
  dist_comm a b := by
    unfold qsym466406_d
    by_cases h : a = b
    · subst h; rfl
    · have h' : b ≠ a := Ne.symm h
      simp only [h, h', if_false]
      by_cases hab : G.Adj a b
      · simp [hab, hab.symm]
      · have : ¬ G.Adj b a := fun hba => hab hba.symm
        simp [hab, this]
  dist_triangle a b c := by
    by_cases hac : a = c
    · subst hac; unfold qsym466406_d; simp only [if_true]
      split_ifs <;> norm_num
    · by_cases hab : a = b
      · subst hab; unfold qsym466406_d; simp
      · by_cases hbc : b = c
        · subst hbc; unfold qsym466406_d; simp
        · linarith [qsym466406_d_le G a c, qsym466406_d_ge G a b hab, qsym466406_d_ge G b c hbc]
  eq_of_dist_eq_zero {a b} h := by
    by_contra hne
    have := qsym466406_d_ge G a b hne
    change qsym466406_d G a b = 0 at h
    linarith

theorem qsym466406_adj_iff {X : Type} (G : SimpleGraph X) (a b : X) :
    G.Adj a b ↔ qsym466406_d G a b = 1 := by
  unfold qsym466406_d
  by_cases h : a = b
  · subst h; simp
  · by_cases hab : G.Adj a b <;> simp [h, hab]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_466406.main := by
  intro X A _ _ G rigid u hu hnc hpres
  classical
  refine ⟨OMA.Helpers.qsym466406_metric G, ?_, u, hu, hnc, ?_⟩
  · intro f x
    letI := OMA.Helpers.qsym466406_metric G
    have hd : ∀ a b, OMA.Helpers.qsym466406_d G (f a) (f b) = OMA.Helpers.qsym466406_d G a b :=
      fun a b => f.dist_eq a b
    let e : G ≃g G := ⟨f.toEquiv, by
      intro a b
      change G.Adj (f a) (f b) ↔ G.Adj a b
      rw [OMA.Helpers.qsym466406_adj_iff, OMA.Helpers.qsym466406_adj_iff, hd]⟩
    exact rigid e x
  · intro i j k l hne
    change OMA.Helpers.qsym466406_d G i k ≠ OMA.Helpers.qsym466406_d G j l at hne
    by_cases hik : i = k
    · subst hik
      have hjl : j ≠ l := by
        intro h; subst h; apply hne; unfold OMA.Helpers.qsym466406_d; simp
      exact hu.rowOrth i j l hjl
    · by_cases hjl : j = l
      · subst hjl
        exact hu.colOrth i k j hik
      · apply hpres
        intro hadj
        apply hne
        unfold OMA.Helpers.qsym466406_d
        simp only [hik, hjl, if_false]
        by_cases h1 : G.Adj i k
        · have h2 : G.Adj j l := hadj ▸ h1
          simp [h1, h2]
        · have h2 : ¬ G.Adj j l := hadj ▸ h1
          simp [h1, h2]
