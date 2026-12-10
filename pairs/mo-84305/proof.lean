import OMAStatements.S_mo_84305

namespace OMA.Helpers

open OMA.S_mo_84305

variable {V : Type} [DecidableEq V] [Fintype V]

theorem mo84305_edge (E : Finset (V × V)) (e : V × V) (he : e ∈ E) :
    (weakGraph E).Reachable e.1 e.2 := by
  by_cases h : e.1 = e.2
  · rw [h]
  · apply SimpleGraph.Adj.reachable
    rw [weakGraph, SimpleGraph.fromRel_adj]
    exact ⟨h, Or.inl he⟩

theorem mo84305_walk (E : Finset (V × V)) (P : Setoid V)
    (h : ∀ e ∈ E, P e.1 e.2) : ∀ {a b : V}, (weakGraph E).Walk a b → P a b := by
  intro a b w
  induction w with
  | nil => exact P.refl _
  | cons hadj _ ih =>
    rw [weakGraph, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨-, hadj | hadj⟩ := hadj
    · exact P.trans (h _ hadj) ih
    · exact P.trans (P.symm (h _ hadj)) ih

theorem mo84305_iff (E : Finset (V × V)) (P : Setoid V) [DecidableRel P.r] :
    (inside E P = E.card ∧ outside E P = 0) ↔ ∀ e ∈ E, P e.1 e.2 := by
  unfold inside outside
  rw [Finset.card_filter_eq_iff, Finset.card_filter_eq_zero_iff]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, fun e he hn => hn (h e he)⟩

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_84305.main := by
  intro V _ _ E
  have hall : ∀ e ∈ E, (OMA.S_mo_84305.partition E) e.1 e.2 :=
    fun e he => OMA.Helpers.mo84305_edge E e he
  refine ⟨(OMA.Helpers.mo84305_iff E _).mpr hall |>.1,
    (OMA.Helpers.mo84305_iff E _).mpr hall |>.2, ?_⟩
  intro P _
  rw [OMA.Helpers.mo84305_iff, Setoid.le_def]
  constructor
  · intro h x y hxy
    obtain ⟨w⟩ := hxy
    exact OMA.Helpers.mo84305_walk E P h w
  · intro h e he
    exact h (hall e he)
