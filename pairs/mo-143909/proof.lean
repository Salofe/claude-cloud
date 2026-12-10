import OMAStatements.S_mo_143909

namespace OMA.Helpers

theorem mo143909_fin {G : Type*} [Group G]
    (h : ∀ a b : G, ∃ c : G, ∃ n m : ℤ, a = c ^ n ∧ b = c ^ m) [DecidableEq G] :
    ∀ S : Finset G, ∃ c : G, Subgroup.closure (S : Set G) ≤ Subgroup.zpowers c := by
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert x S _ ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, n, m, hcd, hxd⟩ := h c x
    refine ⟨d, ?_⟩
    have hcz : Subgroup.zpowers c ≤ Subgroup.zpowers d :=
      Subgroup.zpowers_le.mpr ⟨n, hcd.symm⟩
    rw [Subgroup.closure_le]
    intro y hy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hy
    rcases hy with rfl | hy
    · exact ⟨m, hxd.symm⟩
    · exact hcz (hc (Subgroup.subset_closure hy))

theorem mo143909_main (G : Type*) [Group G] :
    ((∀ a b : G, ∃ c : G, ∃ n m : ℤ, a = c ^ n ∧ b = c ^ m) → ∀ a b : G, a * b = b * a) ∧
    ((∀ a b : G, ∃ c : G, ∃ n m : ℤ, a = c ^ n ∧ b = c ^ m) ↔
      ∀ H : Subgroup G, H.FG → IsCyclic H) := by
  classical
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro h a b
    obtain ⟨c, n, m, rfl, rfl⟩ := h a b
    rw [← zpow_add, ← zpow_add, add_comm]
  · intro h H hH
    obtain ⟨S, hS⟩ := hH
    obtain ⟨c, hc⟩ := mo143909_fin h S
    rw [hS] at hc
    exact Subgroup.isCyclic_of_le hc
  · intro h a b
    let H := Subgroup.closure ({a, b} : Set G)
    have hfg : H.FG := ⟨{a, b}, by simp [H]⟩
    have := h H hfg
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
    have ha : a ∈ H := Subgroup.subset_closure (by simp)
    have hb : b ∈ H := Subgroup.subset_closure (by simp)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨a, ha⟩)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨b, hb⟩)
    refine ⟨(g : G), n, m, ?_, ?_⟩
    · have := congrArg Subtype.val hn
      simpa using this.symm
    · have := congrArg Subtype.val hm
      simpa using this.symm

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_143909.main := by
  intro G _
  exact OMA.Helpers.mo143909_main G
