import OMAStatements.S_mo_352931

/-! Proof for MO 352931: the complete graph is connected (it is nonempty and any two vertices are
equal or adjacent), and two distinct vertices `u, v` have a third vertex `w` adjacent to both,
since there are more than two vertices. -/

namespace OMA.Helpers

theorem mo352931_main : ∀ (V : Type) [Fintype V], 2 < Fintype.card V →
    (⊤ : SimpleGraph V).Connected ∧
      ∀ u v : V, (⊤ : SimpleGraph V).Adj u v →
        ∃ w : V, (⊤ : SimpleGraph V).Adj u w ∧ (⊤ : SimpleGraph V).Adj v w := by
  intro V _ hV
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  refine ⟨SimpleGraph.connected_top, fun u v _ => ?_⟩
  have hc : 2 < (Finset.univ.erase u |>.erase v).card + 2 := by
    have h1 := Finset.card_erase_le (s := Finset.univ.erase u) (a := v)
    have h2 : (Finset.univ.erase u).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    have h3 : (Finset.univ.erase u).card - 1 ≤ ((Finset.univ.erase u).erase v).card :=
      Finset.pred_card_le_card_erase
    omega
  obtain ⟨w, hw⟩ : ((Finset.univ.erase u).erase v).Nonempty := by
    rw [← Finset.card_pos]; omega
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
  exact ⟨w, by simpa [SimpleGraph.top_adj] using hw.2.symm,
    by simpa [SimpleGraph.top_adj] using hw.1.symm⟩

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_352931.main := OMA.Helpers.mo352931_main
