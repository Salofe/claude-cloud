import OMAStatements.S_mo_139522
import Mathlib

open OMA.S_mo_139522

namespace OMA.Helpers

/-- The action of the automorphism pair on bijections. -/
def mo139522_act (V : Type) (A B : SimpleGraph V) : MulAction (AutPair A B) (Equiv.Perm V) :=
  { smul := fun g p => move g p
    one_smul := fun p => by ext x; rfl
    mul_smul := fun g h p => by ext x; rfl }

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_139522.main := by
  intro V _ _ A B
  classical
  let _ : MulAction (AutPair A B) (Equiv.Perm V) := mo139522_act V A B
  let Ω := MulAction.orbitRel.Quotient (AutPair A B) (Equiv.Perm V)
  let _ : Setoid (Equiv.Perm V) := MulAction.orbitRel (AutPair A B) (Equiv.Perm V)
  have _ : Finite (B ≃g B) :=
    Finite.of_injective (fun g : B ≃g B => g.toEquiv) RelIso.toEquiv_injective
  have _ : Finite (A ≃g A) :=
    Finite.of_injective (fun g : A ≃g A => g.toEquiv) RelIso.toEquiv_injective
  let _ : Fintype (B ≃g B) := Fintype.ofFinite _
  let _ : Fintype (A ≃g A) := Fintype.ofFinite _
  let _ : Fintype Ω := Fintype.ofFinite _
  have key : ∀ (i : Ω) (p : Equiv.Perm V),
      (∃ g : AutPair A B, move g (Quotient.out i) = p) ↔ (Quotient.mk' p : Ω) = i := by
    intro i p
    constructor
    · rintro ⟨g, rfl⟩
      have h1 : (Quotient.mk' (move g (Quotient.out i)) : Ω) = Quotient.mk' (Quotient.out i) :=
        Quotient.sound ⟨g, rfl⟩
      exact h1.trans (Quotient.out_eq' i)
    · intro h
      obtain ⟨g, hg⟩ := Quotient.exact (h.trans (Quotient.out_eq' i).symm)
      exact ⟨g, hg⟩
  let n : Ω → ℕ := fun i => Nat.card {p // ∃ g : AutPair A B, move g (Quotient.out i) = p}
  have hn : ∀ i, n i = Fintype.card {p : Equiv.Perm V // (Quotient.mk' p : Ω) = i} := by
    intro i
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun p => key i p))
  refine ⟨Ω, inferInstance, fun i => Quotient.out i, n, ?_, fun i => rfl, ?_, ?_, ?_⟩
  · intro p
    refine ⟨Quotient.mk' p, (key _ p).mpr rfl, fun j hj => ((key j p).mp hj).symm⟩
  · intro i
    have hS : Nat.card {g : AutPair A B // move g (Quotient.out i) = Quotient.out i} =
        Nat.card (MulAction.stabilizer (AutPair A B) (Quotient.out i)) := rfl
    have hO : n i = Nat.card (MulAction.orbit (AutPair A B) (Quotient.out i)) := by
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight (fun p => (MulAction.mem_orbit_iff).symm)
    have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (AutPair A B)
      (Quotient.out i)
    rw [hS, hO, ← Nat.card_prod]
    have hpos : 0 < Nat.card (MulAction.stabilizer (AutPair A B) (Quotient.out i)) :=
      Nat.card_pos
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := (B ≃g B) × (A ≃g A)),
      Nat.card_eq_fintype_card]
    rw [Nat.card_eq_fintype_card] at hpos
    rw [← horb, Nat.mul_div_cancel _ hpos]
  · simp_rw [hn]
    rw [← Fintype.card_perm, ← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (fun p : Equiv.Perm V => (Quotient.mk' p : Ω)))
  · intro M _ f hf
    rw [← Finset.sum_fiberwise Finset.univ (fun p : Equiv.Perm V => (Quotient.mk' p : Ω)) f]
    apply Finset.sum_congr rfl
    intro i _
    have hconst : ∀ p ∈ Finset.univ.filter (fun p : Equiv.Perm V => (Quotient.mk' p : Ω) = i),
        f p = f (Quotient.out i) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨g, rfl⟩ := (key i p).mpr hp
      exact hf g _
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hn, Fintype.card_subtype]
