import OMAStatements.S_mo_221551

namespace OMA.Helpers
open OMA.S_mo_221551

theorem acyl221551_perm : ∀ u v : Fin 3, u ≠ v → ∀ a b : Fin 3, a ≠ b →
    ∃ σ : Equiv.Perm (Fin 3), σ a = u ∧ σ b = v := by decide

theorem acyl221551_dist (a b : V) : Γ.dist a b ≤ 1 := by
  by_cases h : a = b
  · subst h; simp
  · exact (SimpleGraph.dist_eq_one_iff_adj.mpr (by simpa using h)).le

end OMA.Helpers

open OMA.S_mo_221551 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_221551.main := by
  refine ⟨fun v => rfl, fun g h v => rfl, fun g u v => ?_, SimpleGraph.connected_top, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp only [act, SimpleGraph.top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  · intro a b u n _
    apply Set.Finite.subset (Set.toFinite {p : Γ.Walk u u | p.length = n})
    intro p hp
    exact hp.2.1
  · refine ⟨1, fun a b c d => ?_⟩
    have h1 := acyl221551_dist a c
    have h2 := acyl221551_dist b d
    omega
  · refine ⟨⟨{0}, fun v => ⟨0, by simp, (1, Equiv.swap 0 v), by simp [act]⟩⟩,
      ⟨{(0, 1)}, fun e he => ?_, fun u v huv => ?_⟩⟩
    · rw [Finset.mem_singleton] at he
      subst he
      decide
    · obtain ⟨σ, h0, h1⟩ := acyl221551_perm u v (by simpa using huv) 0 1 (by decide)
      exact ⟨(0, 1), by simp, (1, σ), h0, h1⟩
  · intro h
    have := h.card_edgeFinset
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at this
    simp at this
  · refine ⟨0, 1, by decide, ?_⟩
    apply Set.infinite_of_injective_forall_mem
      (f := fun z : ℤ => ((Multiplicative.ofAdd z, 1) : G))
    · intro z w h
      simpa using congrArg Prod.fst h
    · intro z
      exact ⟨rfl, rfl⟩
  · intro H hconn hverts hadj
    obtain ⟨v0, hv0⟩ := hconn.nonempty
    have hv : ∀ w, w ∈ H.verts := by
      intro w
      have := hverts (1, Equiv.swap v0 w) v0 hv0
      simpa [act] using this
    obtain ⟨p⟩ := hconn.preconnected ⟨0, hv 0⟩ ⟨1, hv 1⟩
    have hpos : 0 < p.length := by
      by_contra h0
      have := SimpleGraph.Walk.eq_of_length_eq_zero (p := p) (by omega)
      simp at this
    have hab := p.adj_getVert_succ hpos
    have hab' : H.Adj (p.getVert 0).val (p.getVert (0 + 1)).val := hab
    have hall : ∀ u v, Γ.Adj u v → H.Adj u v := by
      intro u v huv
      obtain ⟨σ, h0, h1⟩ := acyl221551_perm u v (by simpa using huv) _ _ (H.adj_sub hab').ne
      have := hadj (1, σ) _ _ hab'
      simp only [act] at this
      rwa [h0, h1] at this
    apply SimpleGraph.Subgraph.ext
    · ext w
      simp [hv w]
    · funext u v
      apply propext
      constructor
      · intro h
        exact H.adj_sub h
      · intro h
        exact hall u v h
  · refine ⟨2, fun u v p hl hd => ?_⟩
    have := acyl221551_dist u v
    omega
