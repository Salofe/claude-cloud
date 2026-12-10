import OMAStatements.S_mo_122340
import Mathlib

namespace OMA.Helpers.EquitableSearch122340

open OMA.S_mo_122340

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem test_iff (s : Finset (Finset V)) :
    partitionTest s ↔ ∃ P : Finpartition (Finset.univ : Finset V), P.parts = s := by
  constructor
  · rintro ⟨h0, h1⟩
    have uniq : ∀ v : V, ∀ c ∈ s, ∀ d ∈ s, v ∈ c → v ∈ d → c = d := by
      intro v c hc d hd hvc hvd
      have := h1 v
      rw [Finset.card_eq_one] at this
      obtain ⟨e, he⟩ := this
      have hc' : c ∈ s.filter (fun c => v ∈ c) := Finset.mem_filter.mpr ⟨hc, hvc⟩
      have hd' : d ∈ s.filter (fun c => v ∈ c) := Finset.mem_filter.mpr ⟨hd, hvd⟩
      rw [he, Finset.mem_singleton] at hc' hd'
      rw [hc', hd']
    refine ⟨{ parts := s, supIndep := ?_, sup_parts := ?_, bot_notMem := h0 }, rfl⟩
    · rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro c hc d hd hcd
      simp only [Function.onFun, id]
      rw [Finset.disjoint_left]
      intro v hvc hvd
      exact hcd (uniq v c hc d hd hvc hvd)
    · apply Finset.eq_univ_of_forall
      intro v
      have := h1 v
      rw [Finset.card_eq_one] at this
      obtain ⟨e, he⟩ := this
      have he' : e ∈ s.filter (fun c => v ∈ c) := by rw [he]; exact Finset.mem_singleton_self e
      rw [Finset.mem_filter] at he'
      exact Finset.mem_sup.mpr ⟨e, he'.1, he'.2⟩
  · rintro ⟨P, rfl⟩
    refine ⟨P.bot_notMem, fun v => ?_⟩
    obtain ⟨t, ht, hvt⟩ := P.exists_mem (Finset.mem_univ v)
    rw [Finset.card_eq_one]
    refine ⟨t, ?_⟩
    ext c
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, hvc⟩; exact P.eq_of_mem_parts hc ht hvc hvt
    · rintro rfl; exact ⟨ht, hvt⟩

end OMA.Helpers.EquitableSearch122340

open OMA.Helpers.EquitableSearch122340 OMA.S_mo_122340 in
theorem OMA.solution : type_of% @OMA.S_mo_122340.main := by
  intro V _ _ G _
  have part1 : ∀ s, s ∈ search G ↔
      ∃ P : Finpartition (Finset.univ : Finset V), P.parts = s ∧ acceptable G P.parts := by
    intro s
    unfold search
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, ht, ha⟩
      obtain ⟨P, rfl⟩ := (test_iff s).mp ht
      exact ⟨P, rfl, ha⟩
    · rintro ⟨P, rfl, ha⟩
      refine ⟨?_, (test_iff _).mpr ⟨P, rfl⟩, ha⟩
      rw [Finset.mem_powerset]
      intro c _
      rw [Finset.mem_powerset]
      exact Finset.subset_univ c
  refine ⟨part1, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨P, hP⟩
    exact h P.parts ((part1 _).mpr ⟨P, rfl, hP⟩)
  · intro h s hs
    obtain ⟨P, -, hP⟩ := (part1 s).mp hs
    exact h ⟨P, hP⟩
