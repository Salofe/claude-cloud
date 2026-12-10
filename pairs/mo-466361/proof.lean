import OMAStatements.S_mo_466361
import Mathlib

namespace OMA.Helpers.BipartiteAR466361

open Set OMA.S_mo_466361

theorem part1 {X Y : Type*} (edge : X → Y → Prop) (x : X) (y : Y) (I : Set X) (J : Set Y)
    (hI : I ⊆ {u | ¬ edge u y}) (hJ : J ⊆ {v | ¬ edge x v}) :
    (leftEdgeSet edge x I = rightEdgeSet edge y J ↔
      ∀ u v, (remainingGraph edge x y).Reachable u v →
        (selected (edge := edge) (x := x) (y := y) I J u ↔ selected I J v)) := by
  constructor
  · intro heq
    have hadj : ∀ u v, (remainingGraph edge x y).Adj u v →
        (selected (edge := edge) (x := x) (y := y) I J u ↔ selected I J v) := by
      have key : ∀ (a : {u : X // ¬ edge u y}) (b : {v : Y // ¬ edge x v}), edge a b →
          ((a : X) ∈ I ↔ (b : Y) ∈ J) := by
        intro a b hab
        have h1 : ((a : X), (b : Y)) ∈ leftEdgeSet edge x I ↔
            ((a : X), (b : Y)) ∈ rightEdgeSet edge y J := by rw [heq]
        simp only [leftEdgeSet, rightEdgeSet, mem_ofPred_eq] at h1
        constructor
        · intro ha; exact (h1.mp ⟨hab, ha, b.2⟩).2.2
        · intro hb; exact (h1.mpr ⟨hab, a.2, hb⟩).2.1
      rintro (a | b) (a' | b') h
      · exact absurd h id
      · exact key a b' h
      · exact (key a' b h).symm
      · exact absurd h id
    intro u v hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact Iff.rfl
    | tail _ hbc ih => exact ih.trans (hadj _ _ hbc)
  · intro hc
    ext ⟨a, b⟩
    simp only [leftEdgeSet, rightEdgeSet, mem_ofPred_eq]
    constructor
    · rintro ⟨hab, ha, hxb⟩
      have hay : ¬ edge a y := hI ha
      have hr : (remainingGraph edge x y).Reachable (.inl ⟨a, hay⟩) (.inr ⟨b, hxb⟩) :=
        SimpleGraph.Adj.reachable (show edge a b from hab)
      have := (hc _ _ hr).mp ha
      exact ⟨hab, hay, this⟩
    · rintro ⟨hab, hay, hb⟩
      have hxb : ¬ edge x b := hJ hb
      have hr : (remainingGraph edge x y).Reachable (.inl ⟨a, hay⟩) (.inr ⟨b, hxb⟩) :=
        SimpleGraph.Adj.reachable (show edge a b from hab)
      have := (hc _ _ hr).mpr hb
      exact ⟨hab, this, hxb⟩

theorem part2 {X Y : Type*} (edge : X → Y → Prop) (I : Set X) :
    (∃ J, incidenceProduct edge I = restrictedIncidences edge J) ↔
      incidenceProduct edge I = ∅ ∨ distinguishedNeighborhoodClass edge I := by
  constructor
  · rintro ⟨J, hJ⟩
    by_cases hE : incidenceProduct edge I = ∅
    · exact Or.inl hE
    right
    obtain ⟨⟨⟨x, y⟩, z⟩, hp⟩ := Set.nonempty_iff_ne_empty.mpr hE
    have mem : ∀ p, p ∈ incidenceProduct edge I ↔ p ∈ restrictedIncidences edge J := by
      intro p; rw [hJ]
    have hp' := (mem _).mp hp
    simp only [incidenceProduct, restrictedIncidences, mem_ofPred_eq] at hp hp'
    obtain ⟨hxI, hxy, -⟩ := hp
    obtain ⟨-, -, hxz⟩ := hp'
    -- every a ∈ I with a nonneighbor b contains all neighbors of I
    have big : ∀ a ∈ I, ∀ b, ¬ edge a b → ∀ u ∈ I, ∀ c, edge u c → edge a c := by
      intro a ha b hab u hu c huc
      have := (mem ((a, b), c)).mp ⟨ha, hab, u, hu, huc⟩
      exact this.2.2
    have nbr : ∀ a ∈ I, ∀ c, edge a c ↔ edge x c := by
      intro a ha c
      constructor
      · intro hac
        exact big x hxI y hxy a ha c hac
      · intro hxc
        by_cases hall : ∀ b, edge a b
        · exact hall c
        · push Not at hall
          obtain ⟨b, hb⟩ := hall
          exact big a ha b hb x hxI c hxc
    have closure : ∀ u b c, ¬ edge x b → edge x c → ¬ edge u b → edge u c → u ∈ I := by
      intro u b c hxb hxc hub huc
      have h1 := (mem ((x, b), c)).mp ⟨hxI, hxb, x, hxI, hxc⟩
      have h2 : ((u, b), c) ∈ restrictedIncidences edge J := ⟨h1.1, hub, huc⟩
      exact ((mem _).mpr h2).1
    refine ⟨x, ?_, ⟨y, hxy⟩, ⟨z, hxz⟩, closure⟩
    ext u
    simp only [mem_ofPred_eq]
    constructor
    · intro hu c; exact nbr u hu c
    · intro hu
      exact closure u y z hxy hxz (fun h => hxy ((hu y).mp h)) ((hu z).mpr hxz)
  · rintro (hE | ⟨x, hIx, -, -, hcl⟩)
    · exact ⟨∅, by rw [hE]; ext p; simp [restrictedIncidences]⟩
    · have hxI : x ∈ I := by rw [hIx]; intro c; exact Iff.rfl
      refine ⟨{q | ¬ edge x q.1 ∧ edge x q.2}, ?_⟩
      ext ⟨⟨a, b⟩, c⟩
      simp only [incidenceProduct, restrictedIncidences, mem_ofPred_eq]
      have nb : ∀ a ∈ I, ∀ c, edge a c ↔ edge x c := by
        intro a ha; rw [hIx] at ha; exact ha
      constructor
      · rintro ⟨ha, hab, u, hu, huc⟩
        have hxc : edge x c := (nb u hu c).mp huc
        exact ⟨⟨fun h => hab ((nb a ha b).mpr h), hxc⟩, hab, (nb a ha c).mpr hxc⟩
      · rintro ⟨⟨hxb, hxc⟩, hab, hac⟩
        exact ⟨hcl a b c hxb hxc hab hac, hab, x, hxI, hxc⟩

end OMA.Helpers.BipartiteAR466361

open OMA.Helpers.BipartiteAR466361 in
theorem OMA.solution : type_of% @OMA.S_mo_466361.main := by
  intro X Y edge
  exact ⟨fun x y I J hI hJ => part1 edge x y I J hI hJ, fun I => part2 edge I⟩
