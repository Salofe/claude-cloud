import OMAStatements.S_mo_414384
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_414384

/-- Truth under the valuation making every atom false. -/
def mo414384_val : F → Prop
  | .atom _ => False
  | .bot => False
  | .top => True
  | .neg a => ¬ mo414384_val a
  | .conj a b => mo414384_val a ∧ mo414384_val b
  | .disj a b => mo414384_val a ∨ mo414384_val b

theorem mo414384_sound {Γ Δ : List F} (h : PK Γ Δ) :
    (∀ a ∈ Γ, mo414384_val a) → ∃ b ∈ Δ, mo414384_val b := by
  induction h with
  | bot => intro hΓ; exact absurd (hΓ _ (List.mem_singleton_self _)) id
  | top => intro _; exact ⟨_, List.mem_singleton_self _, trivial⟩
  | id n => intro hΓ; exact ⟨_, List.mem_singleton_self _, hΓ _ (List.mem_singleton_self _)⟩
  | exL hp _ ih =>
    intro hΓ
    exact ih (fun a ha => hΓ a (hp.mem_iff.mp ha))
  | exR hp _ ih =>
    intro hΓ
    obtain ⟨b, hb, hv⟩ := ih hΓ
    exact ⟨b, hp.mem_iff.mp hb, hv⟩
  | wkL _ ih =>
    intro hΓ
    exact ih (fun a ha => hΓ a (List.mem_cons_of_mem _ ha))
  | wkR _ ih =>
    intro hΓ
    obtain ⟨b, hb, hv⟩ := ih hΓ
    exact ⟨b, List.mem_cons_of_mem _ hb, hv⟩
  | ctrL _ ih =>
    intro hΓ
    apply ih
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · exact hΓ _ List.mem_cons_self
    · exact hΓ _ List.mem_cons_self
    · exact hΓ a (List.mem_cons_of_mem _ ha)
  | ctrR _ ih =>
    intro hΓ
    obtain ⟨b, hb, hv⟩ := ih hΓ
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · exact ⟨_, List.mem_cons_self, hv⟩
    · exact ⟨_, List.mem_cons_self, hv⟩
    · exact ⟨b, List.mem_cons_of_mem _ hb, hv⟩
  | negL _ ih =>
    intro hΓ
    have hn := hΓ _ List.mem_cons_self
    obtain ⟨b, hb, hv⟩ := ih (fun a ha => hΓ a (List.mem_cons_of_mem _ ha))
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact absurd hv hn
    · exact ⟨b, hb, hv⟩
  | @negR Γ Δ a _ ih =>
    intro hΓ
    by_cases ha : mo414384_val a
    · obtain ⟨b, hb, hv⟩ := ih (fun c hc => by
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact ha
        · exact hΓ c hc)
      exact ⟨b, List.mem_cons_of_mem _ hb, hv⟩
    · exact ⟨_, List.mem_cons_self, ha⟩
  | andL₁ _ ih =>
    intro hΓ
    have hc := hΓ _ List.mem_cons_self
    apply ih
    intro c hc'
    simp only [List.mem_cons] at hc'
    rcases hc' with rfl | hc'
    · exact hc.1
    · exact hΓ c (List.mem_cons_of_mem _ hc')
  | andL₂ _ ih =>
    intro hΓ
    have hc := hΓ _ List.mem_cons_self
    apply ih
    intro c hc'
    simp only [List.mem_cons] at hc'
    rcases hc' with rfl | hc'
    · exact hc.2
    · exact hΓ c (List.mem_cons_of_mem _ hc')
  | andR _ _ ih1 ih2 =>
    intro hΓ
    obtain ⟨b1, hb1, hv1⟩ := ih1 hΓ
    obtain ⟨b2, hb2, hv2⟩ := ih2 hΓ
    simp only [List.mem_cons] at hb1 hb2
    rcases hb1 with rfl | hb1
    · rcases hb2 with rfl | hb2
      · exact ⟨_, List.mem_cons_self, hv1, hv2⟩
      · exact ⟨b2, List.mem_cons_of_mem _ hb2, hv2⟩
    · exact ⟨b1, List.mem_cons_of_mem _ hb1, hv1⟩
  | orL _ _ ih1 ih2 =>
    intro hΓ
    have hc := hΓ _ List.mem_cons_self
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
  | orR₁ _ ih =>
    intro hΓ
    obtain ⟨b, hb, hv⟩ := ih hΓ
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, Or.inl hv⟩
    · exact ⟨b, List.mem_cons_of_mem _ hb, hv⟩
  | orR₂ _ ih =>
    intro hΓ
    obtain ⟨b, hb, hv⟩ := ih hΓ
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, Or.inr hv⟩
    · exact ⟨b, List.mem_cons_of_mem _ hb, hv⟩
  | cut _ _ ih1 ih2 =>
    intro hΓ
    obtain ⟨b, hb, hv⟩ := ih1 (fun c hc => hΓ c (List.mem_append_left _ hc))
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · obtain ⟨d, hd, hdv⟩ := ih2 (fun c hc => by
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact hv
        · exact hΓ c (List.mem_append_right _ hc))
      exact ⟨d, List.mem_append_right _ hd, hdv⟩
    · exact ⟨b, List.mem_append_left _ hb, hv⟩

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_414384.main := by
  intro h
  obtain ⟨b, hb, _⟩ := mo414384_sound h (fun a ha => absurd ha List.not_mem_nil)
  exact absurd hb List.not_mem_nil
