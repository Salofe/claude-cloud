import OMAStatements.S_mo_265818

namespace OMA.Helpers

open OMA.S_mo_265818

theorem mo265818_map_mk {E : Type*} [Group E] (G : Subgroup E) (g : G) :
    ConjClasses.map G.subtype (ConjClasses.mk g) = ConjClasses.mk (g : E) := rfl

theorem mo265818_part1 {E : Type*} [Group E] (G : Subgroup E) (hG : G.index = 2) :
    outerColumns G = (Set.range (ConjClasses.map G.subtype))ᶜ := by
  have hN := Subgroup.normal_of_index_eq_two hG
  ext c
  constructor
  · rintro ⟨x, hx, rfl⟩ ⟨d, hd⟩
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective d
    rw [mo265818_map_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hd
    obtain ⟨c, hc⟩ := hd
    apply hx
    rw [← hc]
    exact hN.conj_mem _ g.2 c
  · intro hc
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    refine ⟨x, fun hx => hc ⟨ConjClasses.mk ⟨x, hx⟩, rfl⟩, rfl⟩

theorem mo265818_odd {E : Type*} [Group E] [Finite E] (G : Subgroup E) (hG : G.index = 2)
    (x : E) (hx : Odd (orderOf x)) : x ∈ G := by
  obtain ⟨k, hk⟩ := hx
  have h1 : x ^ (orderOf x) ∈ G := by rw [pow_orderOf_eq_one]; exact G.one_mem
  rw [hk, pow_succ, pow_mul] at h1
  have h2 : (x ^ 2) ^ k ∈ G := G.pow_mem (Subgroup.sq_mem_of_index_two hG x) k
  exact ((Subgroup.mul_mem_iff_of_index_two hG).mp h1).mp h2

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_265818.main := by
  intro E _ _ G hG
  have h1 := OMA.Helpers.mo265818_part1 G hG
  refine ⟨h1, fun x hx => ?_⟩
  have hxG := OMA.Helpers.mo265818_odd G hG x hx
  have hr : ConjClasses.mk x ∈ Set.range (ConjClasses.map G.subtype) := ⟨ConjClasses.mk ⟨x, hxG⟩, rfl⟩
  refine ⟨hr, ?_⟩
  rw [h1]
  exact fun h => h hr
