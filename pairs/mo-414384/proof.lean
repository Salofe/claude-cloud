import OMAStatements.S_mo_414384
import Mathlib

/-! Soundness: every derivable sequent `Γ ⊢ Δ` is valid under every truth assignment (if all of
`Γ` hold then some formula of `Δ` holds), by induction on derivations. The empty sequent is not
valid, so it is not derivable. -/

namespace OMA.Helpers.MO414384

open OMA.S_mo_414384

def ev (v : Nat → Bool) : F → Prop
  | .atom n => v n = true
  | .bot => False
  | .top => True
  | .neg a => ¬ ev v a
  | .conj a b => ev v a ∧ ev v b
  | .disj a b => ev v a ∨ ev v b

def Valid (Γ Δ : List F) : Prop :=
  ∀ v : Nat → Bool, (∀ a ∈ Γ, ev v a) → ∃ b ∈ Δ, ev v b

theorem sound {Γ Δ : List F} (h : PK Γ Δ) : Valid Γ Δ := by
  induction h with
  | bot => intro v hv; exact (hv F.bot (by simp)).elim
  | top => intro v _; exact ⟨.top, by simp, by simp [ev]⟩
  | id n => intro v hv; exact ⟨.atom n, by simp, hv _ (by simp)⟩
  | exL hp _ ih =>
    intro v hv; exact ih v (fun a ha => hv a (hp.mem_iff.mp ha))
  | exR hp _ ih =>
    intro v hv
    obtain ⟨b, hb, hb'⟩ := ih v hv
    exact ⟨b, hp.mem_iff.mp hb, hb'⟩
  | wkL _ ih =>
    intro v hv; exact ih v (fun a ha => hv a (List.mem_cons_of_mem _ ha))
  | wkR _ ih =>
    intro v hv
    obtain ⟨b, hb, hb'⟩ := ih v hv
    exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩
  | ctrL _ ih =>
    intro v hv
    exact ih v (fun a ha => by
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | ha
      · exact hv _ (by simp)
      · exact hv _ (by simp)
      · exact hv a (List.mem_cons_of_mem _ ha))
  | ctrR _ ih =>
    intro v hv
    obtain ⟨b, hb, hb'⟩ := ih v hv
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · exact ⟨_, by simp, hb'⟩
    · exact ⟨_, by simp, hb'⟩
    · exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩
  | @negL Γ Δ a _ ih =>
    intro v hv
    obtain ⟨b, hb, hb'⟩ := ih v (fun c hc => hv c (List.mem_cons_of_mem _ hc))
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact absurd hb' (hv (F.neg b) (by simp))
    · exact ⟨b, hb, hb'⟩
  | @negR Γ Δ a _ ih =>
    intro v hv
    by_cases ha : ev v a
    · obtain ⟨b, hb, hb'⟩ := ih v (fun c hc => by
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact ha
        · exact hv c hc)
      exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩
    · exact ⟨.neg a, by simp, ha⟩
  | @andL₁ Γ Δ a b _ ih =>
    intro v hv
    have hab : ev v (F.conj a b) := hv (F.conj a b) (by simp)
    exact ih v (fun c hc => by
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hab.1
      · exact hv c (List.mem_cons_of_mem _ hc))
  | @andL₂ Γ Δ a b _ ih =>
    intro v hv
    have hab : ev v (F.conj a b) := hv (F.conj a b) (by simp)
    exact ih v (fun c hc => by
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hab.2
      · exact hv c (List.mem_cons_of_mem _ hc))
  | @andR Γ Δ a b _ _ iha ihb =>
    intro v hv
    obtain ⟨c, hc, hc'⟩ := iha v hv
    obtain ⟨d, hd, hd'⟩ := ihb v hv
    simp only [List.mem_cons] at hc hd
    rcases hc with rfl | hc
    · rcases hd with rfl | hd
      · exact ⟨.conj c d, by simp, hc', hd'⟩
      · exact ⟨d, List.mem_cons_of_mem _ hd, hd'⟩
    · exact ⟨c, List.mem_cons_of_mem _ hc, hc'⟩
  | @orL Γ Δ a b _ _ iha ihb =>
    intro v hv
    have hab : ev v (F.disj a b) := hv (F.disj a b) (by simp)
    rcases hab with ha | hb
    · exact iha v (fun c hc => by
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact ha
        · exact hv c (List.mem_cons_of_mem _ hc))
    · exact ihb v (fun c hc => by
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact hb
        · exact hv c (List.mem_cons_of_mem _ hc))
  | @orR₁ Γ Δ a b _ ih =>
    intro v hv
    obtain ⟨c, hc, hc'⟩ := ih v hv
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨.disj c b, by simp, Or.inl hc'⟩
    · exact ⟨c, List.mem_cons_of_mem _ hc, hc'⟩
  | @orR₂ Γ Δ a b _ ih =>
    intro v hv
    obtain ⟨c, hc, hc'⟩ := ih v hv
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨.disj a c, by simp, Or.inr hc'⟩
    · exact ⟨c, List.mem_cons_of_mem _ hc, hc'⟩
  | @cut Γ Δ Ξ Λ a _ _ ih1 ih2 =>
    intro v hv
    obtain ⟨c, hc, hc'⟩ := ih1 v (fun d hd => hv d (List.mem_append_left _ hd))
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · obtain ⟨d, hd, hd'⟩ := ih2 v (fun e he => by
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact hc'
        · exact hv e (List.mem_append_right _ he))
      exact ⟨d, List.mem_append_right _ hd, hd'⟩
    · exact ⟨c, List.mem_append_left _ hc, hc'⟩

end OMA.Helpers.MO414384

open OMA.Helpers.MO414384 in
theorem OMA.solution : type_of% @OMA.S_mo_414384.main := by
  intro h
  obtain ⟨b, hb, _⟩ := sound h (fun _ => false) (by simp)
  simp at hb
