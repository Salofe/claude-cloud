import OMAStatements.S_mo_37081

namespace OMA.Helpers

open OMA.S_mo_37081

theorem rqm37081_agree {P : Type _} {O : P → Type _}
    {rule : (T : Set P) → ((p : T) → O p) → Prop} {I : Type _} {V : I → Set P}
    (r : ∀ i, Record O rule (V i))
    (hc : ∀ i j, forget (Set.inter_subset_left (s := V i) (t := V j)) (r i) =
          forget Set.inter_subset_right (r j))
    (i j : I) (p : P) (hi : p ∈ V i) (hj : p ∈ V j) :
    (r i).val ⟨p, hi⟩ = (r j).val ⟨p, hj⟩ := by
  have h := congrArg (fun x => x.val ⟨p, ⟨hi, hj⟩⟩) (hc i j)
  simpa [forget] using h

end OMA.Helpers

open OMA.S_mo_37081 in
theorem OMA.solution : type_of% @OMA.S_mo_37081.main := by
  intro P O rule
  refine ⟨fun U r => rfl, fun h k r => rfl, ?_⟩
  intro I U V h hcov hcmp r hc
  classical
  let idx : U → I := fun p => Classical.choose (hcov p.1 p.2)
  have hidx : ∀ p : U, p.1 ∈ V (idx p) := fun p => Classical.choose_spec (hcov p.1 p.2)
  let f : (p : U) → O p := fun p => (r (idx p)).val ⟨p.1, hidx p⟩
  have hf : ∀ (i : I) (p : U) (hp : p.1 ∈ V i), f p = (r i).val ⟨p.1, hp⟩ := by
    intro i p hp
    exact OMA.Helpers.rqm37081_agree r hc (idx p) i p.1 (hidx p) hp
  have hvalid : ∀ (T : Set P) (hT : T ⊆ U), rule T (fun p => f ⟨p, hT p.property⟩) := by
    intro T hT
    by_cases hall : ∃ q, ¬ rule T q
    · obtain ⟨i, hi⟩ := hcmp T hT hall
      have := (r i).property T hi
      convert this using 2 with p
      exact hf i ⟨p, hT p.property⟩ (hi p.property)
    · push_neg at hall
      exact hall _
  refine ⟨⟨f, hvalid⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext p
    exact hf i ⟨p.1, h i p.2⟩ p.2
  · intro s hs
    apply Subtype.ext
    funext p
    have := congrArg (fun x => x.val ⟨p.1, hidx p⟩) (hs (idx p))
    simpa [forget, f] using this
