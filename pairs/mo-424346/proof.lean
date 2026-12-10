import OMAStatements.S_mo_424346

namespace OMA.Helpers
open OMA.S_mo_424346

universe v

theorem sierp424346_pred_ext {C : Obj.{v}} {P Q : Pred C} (ha : ∀ c, P.a c ↔ Q.a c)
    (hb : ∀ c, P.b c ↔ Q.b c) : P = Q := by
  cases P with
  | mk Pa Pb Pc =>
    cases Q with
    | mk Qa Qb Qc =>
      have h1 : Pa = Qa := funext fun c => propext (ha c)
      have h2 : Pb = Qb := funext fun c => propext (hb c)
      subst h1 h2
      rfl

theorem sierp424346_hom_ext {X Y : Obj.{v}} {g h : Hom X Y} (ha : g.a = h.a) (hb : g.b = h.b) :
    g = h := by
  cases g; cases h; subst ha hb; rfl

end OMA.Helpers

open OMA.S_mo_424346 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_424346.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C P Q R
    refine ⟨⟨fun c h => h.elim, fun c h => h.elim⟩, ⟨fun _ _ => trivial, fun _ _ => trivial⟩,
      ?_, ?_, ?_⟩
    · constructor
      · intro h
        exact ⟨⟨fun c hc => (h.1 c hc).1, fun c hc => (h.2 c hc).1⟩,
          ⟨fun c hc => (h.1 c hc).2, fun c hc => (h.2 c hc).2⟩⟩
      · intro h
        exact ⟨fun c hc => ⟨h.1.1 c hc, h.2.1 c hc⟩, fun c hc => ⟨h.1.2 c hc, h.2.2 c hc⟩⟩
    · constructor
      · intro h
        exact ⟨⟨fun c hc => h.1 c (Or.inl hc), fun c hc => h.2 c (Or.inl hc)⟩,
          ⟨fun c hc => h.1 c (Or.inr hc), fun c hc => h.2 c (Or.inr hc)⟩⟩
      · intro h
        exact ⟨fun c hc => hc.elim (h.1.1 c) (h.2.1 c), fun c hc => hc.elim (h.1.2 c) (h.2.2 c)⟩
    · constructor
      · intro h
        refine ⟨fun c hR => ⟨fun hP => h.1 c ⟨hR, hP⟩, fun hP => h.2 _ ⟨R.closed c hR, hP⟩⟩,
          fun c hR hP => h.2 c ⟨hR, hP⟩⟩
      · intro h
        exact ⟨fun c hc => (h.1 c hc.1).1 hc.2, fun c hc => h.2 c hc.1 hc.2⟩
  · intro C X P Q
    constructor
    · constructor
      · intro h
        exact ⟨fun z hz => h.1 z.1 ⟨z.2, hz⟩, fun z hz => h.2 z.1 ⟨z.2, hz⟩⟩
      · intro h
        exact ⟨fun c ⟨x, hx⟩ => h.1 (c, x) hx, fun c ⟨x, hx⟩ => h.2 (c, x) hx⟩
    · constructor
      · intro h
        exact ⟨fun c hc => ⟨fun x => h.1 (c, x) hc, fun y => h.2 (C.r c, y) (Q.closed c hc)⟩,
          fun c hc y => h.2 (c, y) hc⟩
      · intro h
        exact ⟨fun z hz => (h.1 z.1 hz).1 z.2, fun z hz => h.2 z.1 hz z.2⟩
  · intro C D X g P
    constructor
    · exact sierp424346_pred_ext (fun c => Iff.rfl) (fun c => Iff.rfl)
    · refine sierp424346_pred_ext (fun c => ?_) (fun c => Iff.rfl)
      change ((∀ x, P.a (g.a c, x)) ∧ (∀ y, P.b (D.r (g.a c), y))) ↔
        ((∀ x, P.a (g.a c, x)) ∧ (∀ y, P.b (g.b (C.r c), y)))
      rw [g.comm]
  · intro X P
    constructor
    · intro h
      exact ⟨fun x => h.1 (x, x) rfl, fun x => h.2 (x, x) rfl⟩
    · intro h
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · obtain ⟨z1, z2⟩ := z
        change z1 = z2 at hz
        subst hz
        exact h.1 z1
      · obtain ⟨z1, z2⟩ := z
        change z1 = z2 at hz
        subst hz
        exact h.2 z1
  · intro C X P
    let g : Hom C (power X) :=
      ⟨fun c => ⟨fun x => P.a (c, x), fun y => P.b (C.r c, y), fun x h => P.closed (c, x) h⟩,
        fun c y => P.b (c, y), fun c => rfl⟩
    refine ⟨g, sierp424346_pred_ext (fun z => Iff.rfl) (fun z => Iff.rfl), ?_⟩
    intro h hh
    have ha : ∀ c x, (h.a c).a x ↔ P.a (c, x) := fun c x => by
      rw [← hh]; exact Iff.rfl
    have hb : ∀ c y, h.b c y ↔ P.b (c, y) := fun c y => by
      rw [← hh]; exact Iff.rfl
    have hbf : h.b = g.b := funext fun c => funext fun y => propext (hb c y)
    apply sierp424346_hom_ext _ hbf
    funext c
    apply sierp424346_pred_ext (fun x => ha c x)
    intro y
    have hc := h.comm c
    change (h.a c).b = h.b (C.r c) at hc
    rw [hc, hb]
  · intro X T
    constructor
    · refine ⟨⟨fun g => g.b, fun f => ⟨fun x => f (X.r x), f, fun _ => rfl⟩, ?_, ?_⟩, fun g => rfl⟩
      · intro g
        cases g with
        | mk a b comm =>
          have e : (fun x => b (X.r x)) = a := funext fun x => (comm x).symm
          subst e
          rfl
      · intro f; rfl
    · refine ⟨⟨fun g => g.a, fun f => ⟨f, fun t => X.r (f t), fun _ => rfl⟩, ?_, ?_⟩, fun g => rfl⟩
      · intro g
        cases g with
        | mk a b comm =>
          have e : (fun t => X.r (a t)) = b := funext fun t => comm t
          subst e
          rfl
      · intro f; rfl
