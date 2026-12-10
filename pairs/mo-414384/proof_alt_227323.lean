import OMAStatements.S_mo_414384
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_414384

/-- Truth under the valuation making every variable false. -/
def mo414384_tv : Form → Prop
  | .var _ => False
  | .top => True
  | .bot => False
  | .neg a => ¬ mo414384_tv a
  | .disj a b => mo414384_tv a ∨ mo414384_tv b
  | .conj a b => mo414384_tv a ∧ mo414384_tv b

theorem mo414384_sound2 {Γ Δ : List Form} (h : Deriv Γ Δ) :
    (∀ a ∈ Γ, mo414384_tv a) → ∃ b ∈ Δ, mo414384_tv b := by
  induction h with
  | ax_bot => intro hΓ; exact absurd (hΓ _ (List.mem_singleton_self _)) id
  | ax_top => intro _; exact ⟨_, List.mem_singleton_self _, trivial⟩
  | ax_atom n => intro hΓ; exact ⟨_, List.mem_singleton_self _, hΓ _ (List.mem_singleton_self _)⟩
  | wl A _ ih => intro hΓ; exact ih (fun a ha => hΓ a (List.mem_cons_of_mem _ ha))
  | wr A _ ih =>
    intro hΓ
    obtain ⟨b, hb, hv⟩ := ih hΓ
    exact ⟨b, List.mem_append_left _ hb, hv⟩
  | xl A B _ ih =>
    intro hΓ
    apply ih
    intro a ha
    apply hΓ
    simp only [List.mem_append, List.mem_cons] at ha ⊢
    tauto
  | xr A B _ ih =>
    intro hΓ
    obtain ⟨b, hb, hv⟩ := ih hΓ
    refine ⟨b, ?_, hv⟩
    simp only [List.mem_append, List.mem_cons] at hb ⊢
    tauto
  | cl A _ ih =>
    intro hΓ
    apply ih
    intro a ha
    apply hΓ
    simp only [List.mem_cons] at ha ⊢
    tauto
  | cr A _ ih =>
    intro hΓ
    obtain ⟨b, hb, hv⟩ := ih hΓ
    refine ⟨b, ?_, hv⟩
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil] at hb ⊢
    tauto
  | negl A _ ih =>
    intro hΓ
    have hn : ¬ mo414384_tv A := hΓ _ List.mem_cons_self
    obtain ⟨b, hb, hv⟩ := ih (fun a ha => hΓ a (List.mem_cons_of_mem _ ha))
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact ⟨b, hb, hv⟩
    · exact absurd hv hn
  | negr A _ ih =>
    intro hΓ
    by_cases ha : mo414384_tv A
    · obtain ⟨b, hb, hv⟩ := ih (fun c hc => by
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact ha
        · exact hΓ c hc)
      exact ⟨b, List.mem_append_left _ hb, hv⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ha⟩
  | conjl A B _ ih =>
    intro hΓ
    have hc : mo414384_tv A ∧ mo414384_tv B := hΓ _ List.mem_cons_self
    apply ih
    intro c hc'
    simp only [List.mem_cons] at hc'
    rcases hc' with rfl | rfl | hc'
    · exact hc.1
    · exact hc.2
    · exact hΓ c (List.mem_cons_of_mem _ hc')
  | conjr A B _ _ ih1 ih2 =>
    intro hΓ
    obtain ⟨b1, hb1, hv1⟩ := ih1 hΓ
    obtain ⟨b2, hb2, hv2⟩ := ih2 hΓ
    simp only [List.mem_append, List.mem_singleton] at hb1 hb2
    rcases hb1 with hb1 | rfl
    · exact ⟨b1, List.mem_append_left _ hb1, hv1⟩
    · rcases hb2 with hb2 | rfl
      · exact ⟨b2, List.mem_append_left _ hb2, hv2⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hv1, hv2⟩
  | disjl A B _ _ ih1 ih2 =>
    intro hΓ
    have hc : mo414384_tv A ∨ mo414384_tv B := hΓ _ List.mem_cons_self
    rcases hc with hc | hc
    · apply ih1
      intro c hc'
      simp only [List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · exact hc
      · exact hΓ c (List.mem_cons_of_mem _ hc')
    · apply ih2
      intro c hc'
      simp only [List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · exact hc
      · exact hΓ c (List.mem_cons_of_mem _ hc')
  | disjr A B _ ih =>
    intro hΓ
    obtain ⟨b, hb, hv⟩ := ih hΓ
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hb
    rcases hb with hb | rfl | rfl
    · exact ⟨b, List.mem_append_left _ hb, hv⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Or.inl hv⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Or.inr hv⟩
  | cut A _ _ ih1 ih2 =>
    intro hΓ
    obtain ⟨b, hb, hv⟩ := ih1 hΓ
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact ⟨b, hb, hv⟩
    · exact ih2 (fun c hc => by
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact hv
        · exact hΓ c hc)

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_414384.main := by
  intro h
  obtain ⟨b, hb, _⟩ := mo414384_sound2 h (fun a ha => absurd ha List.not_mem_nil)
  exact absurd hb List.not_mem_nil
