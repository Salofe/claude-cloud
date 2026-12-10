import OMAStatements.S_mo_469142
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_469142 Finset

open Classical in
/-- The accepted words, built by the same recursion as `enumerate`. -/
noncomputable def m469W {m : ℕ} (sep : Bool) : ℕ → Option (Fin m) → Profile m →
    Finset (List (Fin m))
  | 0, _, c => if ∀ a, c a = 0 then {[]} else ∅
  | n + 1, last, c =>
      (univ.filter (fun a => 0 < c a ∧ Allowed sep last a)).biUnion
        (fun a => (m469W sep n (some a) (Lower c a)).image (List.cons a))

theorem m469_count_iff {m : ℕ} (c : Profile m) (a : Fin m) (t : List (Fin m)) :
    (∀ b, (a :: t).count b = c b) ↔ (0 < c a ∧ ∀ b, t.count b = Lower c a b) := by
  constructor
  · intro h
    refine ⟨?_, fun b => ?_⟩
    · have := h a
      rw [List.count_cons_self] at this
      omega
    · have := h b
      unfold Lower
      by_cases hb : b = a
      · subst hb
        rw [List.count_cons_self] at this
        simp only [if_true]
        omega
      · rw [List.count_cons_of_ne (Ne.symm hb)] at this
        simp only [hb, if_false]
        exact this
  · rintro ⟨hpos, h⟩ b
    have := h b
    unfold Lower at this
    by_cases hb : b = a
    · subst hb
      rw [List.count_cons_self]
      simp only [if_true] at this
      omega
    · rw [List.count_cons_of_ne (Ne.symm hb)]
      simp only [hb, if_false] at this
      exact this

theorem m469_mem {m : ℕ} (sep : Bool) : ∀ (n : ℕ) (last : Option (Fin m)) (c : Profile m)
    (w : List (Fin m)), w ∈ m469W sep n last c ↔ Accepted sep last c n w := by
  intro n
  induction n with
  | zero =>
    intro last c w
    simp only [m469W, Accepted]
    by_cases hc : ∀ a, c a = 0
    · rw [if_pos hc, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨rfl, fun a => by simp [hc a], trivial⟩
      · rintro ⟨hl, -, -⟩
        exact List.length_eq_zero_iff.mp hl
    · rw [if_neg hc]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨hl, hcount, -⟩
      apply hc
      intro a
      rw [← hcount a, List.length_eq_zero_iff.mp hl]
      simp
  | succ n ih =>
    intro last c w
    simp only [m469W, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨a, ⟨hpos, hall⟩, t, ht, rfl⟩
      obtain ⟨hl, hcount, hsep⟩ := (ih _ _ t).mp ht
      exact ⟨by simp [hl], (m469_count_iff c a t).mpr ⟨hpos, hcount⟩, hall, hsep⟩
    · rintro ⟨hl, hcount, hsep⟩
      cases w with
      | nil => simp at hl
      | cons a t =>
        obtain ⟨hpos, hcount'⟩ := (m469_count_iff c a t).mp hcount
        exact ⟨a, ⟨hpos, hsep.1⟩, t, (ih _ _ t).mpr ⟨by simpa using hl, hcount', hsep.2⟩, rfl⟩

theorem m469_card {m : ℕ} (sep : Bool) : ∀ (n : ℕ) (last : Option (Fin m)) (c : Profile m),
    (m469W sep n last c).card = enumerate sep n last c := by
  classical
  intro n
  induction n with
  | zero =>
    intro last c
    simp only [m469W, enumerate]
    split_ifs <;> simp
  | succ n ih =>
    intro last c
    simp only [m469W, enumerate]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr (by congr) fun a _ => ?_
      rw [Finset.card_image_of_injective _ (List.cons_injective), ih]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw hw'
      simp only [Finset.mem_image] at hw hw'
      obtain ⟨t, -, rfl⟩ := hw
      obtain ⟨t', -, h⟩ := hw'
      exact hab (List.cons_eq_cons.mp h).1.symm

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_469142.main := by
  intro m n sep last c
  exact ⟨m469W sep n last c, m469_mem sep n last c, m469_card sep n last c⟩
