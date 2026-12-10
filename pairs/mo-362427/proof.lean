import OMAStatements.S_mo_362427

theorem OMA.solution : type_of% @OMA.S_mo_362427.main := by
  refine ⟨⟨SimpleGraph.cycleGraph 4, inferInstance, ⟨SimpleGraph.cycleGraph_connected,
    fun v => SimpleGraph.cycleGraph_degree_three_le, by decide⟩, by decide⟩, ?_⟩
  intro V _ G _ ⟨hconn, hdeg, htri⟩
  classical
  obtain ⟨v⟩ := hconn.nonempty
  have hv := hdeg v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_two] at hv
  obtain ⟨a, b, hab, hvab⟩ := hv
  have ha : G.Adj v a := by
    rw [← SimpleGraph.mem_neighborFinset, hvab]; simp
  have hb : G.Adj v b := by
    rw [← SimpleGraph.mem_neighborFinset, hvab]; simp
  have hda := hdeg a
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_two] at hda
  obtain ⟨x, y, hxy, haxy⟩ := hda
  have hav : G.Adj a v := ha.symm
  have hva : v ∈ G.neighborFinset a := by simpa using hav
  rw [haxy] at hva
  obtain ⟨c, hac, hcv⟩ : ∃ c, G.Adj a c ∧ c ≠ v := by
    rcases Finset.mem_insert.mp hva with h | h
    · refine ⟨y, ?_, ?_⟩
      · rw [← SimpleGraph.mem_neighborFinset, haxy]; simp
      · rw [h]; exact hxy.symm
    · refine ⟨x, ?_, ?_⟩
      · rw [← SimpleGraph.mem_neighborFinset, haxy]; simp
      · rw [Finset.mem_singleton.mp h]; exact hxy
  have hcb : c ≠ b := by
    rintro rfl
    exact htri v a c ha hac hb.symm
  have hca : c ≠ a := (G.ne_of_adj hac).symm
  have hva' : v ≠ a := G.ne_of_adj ha
  have hvb : v ≠ b := G.ne_of_adj hb
  have h4 : ({v, a, b, c} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair hcb.symm]
    · simp [hab, hca.symm]
    · simp [hva', hvb, hcv.symm]
  have hcard : 4 ≤ Fintype.card V := by
    rw [← h4]
    exact Finset.card_le_univ _
  refine ⟨hcard, ?_⟩
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega
