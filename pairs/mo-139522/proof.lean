import OMAStatements.S_mo_139522
import Mathlib

/-! `move` is a group action of `Aut B × Aut A` on bijections. Take the orbit space as index type,
`Quotient.out` as representatives and orbit sizes as `n`. Uniqueness of the orbit is the quotient
map; the formula for `n` is orbit-stabilizer; the sums come from decomposing the bijections into
orbits (`selfEquivSigmaOrbits`) and invariance of `f` on each orbit. -/

namespace OMA.Helpers.MO139522

open OMA.S_mo_139522

variable {V : Type} (A B : SimpleGraph V)

def act : MulAction (AutPair A B) (Equiv.Perm V) where
  smul g p := move g p
  one_smul p := by ext x; rfl
  mul_smul g h p := by ext x; rfl

end OMA.Helpers.MO139522

open OMA.S_mo_139522 OMA.Helpers.MO139522 MulAction in
theorem OMA.solution : type_of% @OMA.S_mo_139522.main := by
  intro V _ _ A B
  classical
  let _inst := act A B
  let G := AutPair A B
  let I := MulAction.orbitRel.Quotient G (Equiv.Perm V)
  have : Fintype I := Fintype.ofFinite I
  let rep : I → Equiv.Perm V := fun i => i.out
  have smul_eq : ∀ (g : G) (p : Equiv.Perm V), g • p = move g p := fun _ _ => rfl
  have orb : ∀ (r p : Equiv.Perm V), p ∈ orbit G r ↔ ∃ g : G, move g r = p := by
    intro r p; rfl
  have orbCard : ∀ r : Equiv.Perm V,
      Nat.card {p // ∃ g : G, move g r = p} = Nat.card (orbit G r) := by
    intro r
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun p => (orb r p).symm))
  have stabCard : ∀ r : Equiv.Perm V,
      Nat.card {g : G // move g r = r} = Nat.card (stabilizer G r) := by
    intro r
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun g => by
      rw [mem_stabilizer_iff, smul_eq]))
  have osp : ∀ r : Equiv.Perm V,
      Nat.card (orbit G r) * Nat.card (stabilizer G r) = Nat.card G := by
    intro r
    have h1 := (stabilizer G r).card_mul_index
    rw [index_stabilizer, ← Nat.card_coe_set_eq] at h1
    rw [mul_comm]; exact h1
  -- sums over orbits
  have sumDecomp : ∀ (M : Type) [AddCommMonoid M] (f : Equiv.Perm V → M),
      (∀ g : G, ∀ p, f (move g p) = f p) →
      (∑ p, f p) = ∑ i : I, Nat.card {p // ∃ g : G, move g (rep i) = p} • f (rep i) := by
    intro M _ f hf
    rw [← Fintype.sum_equiv (selfEquivSigmaOrbits G (Equiv.Perm V)).symm
      (fun x => f x.2) f (fun _ => rfl), Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    have hconst : ∀ x : orbit G (Quotient.out i), f x = f (rep i) := by
      rintro ⟨x, hx⟩
      obtain ⟨g, rfl⟩ := (orb _ _).mp hx
      exact hf g _
    rw [Finset.sum_congr rfl (fun x _ => hconst x), Finset.sum_const, Finset.card_univ,
      orbCard, Nat.card_eq_fintype_card]
  refine ⟨I, inferInstance, rep, fun i => Nat.card {p // ∃ g : G, move g (rep i) = p}, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro p
    refine ⟨Quotient.mk _ p, ?_, ?_⟩
    · have hq : (Quotient.mk _ (rep (Quotient.mk _ p)) : I) = Quotient.mk _ p :=
        Quotient.out_eq _
      obtain ⟨g, hg⟩ := Quotient.exact hq
      have hg' : g • p = rep (Quotient.mk _ p) := hg
      exact ⟨g⁻¹, by rw [← smul_eq, ← hg', inv_smul_smul]⟩
    · rintro j ⟨g, hg⟩
      have : (Quotient.mk _ p : I) = Quotient.mk _ (rep j) :=
        Quotient.sound ⟨g, hg⟩
      rw [this]
      exact (Quotient.out_eq j).symm
  · intro i; rfl
  · intro i
    show Nat.card {p // ∃ g : G, move g (rep i) = p} = _
    rw [orbCard, stabCard, ← Nat.card_prod]
    have fB : Finite (B ≃g B) := Finite.of_injective (fun f : B ≃g B => f.toEquiv)
      (fun f g h => RelIso.ext (fun x => congrArg (fun e : V ≃ V => e x) h))
    have fA : Finite (A ≃g A) := Finite.of_injective (fun f : A ≃g A => f.toEquiv)
      (fun f g h => RelIso.ext (fun x => congrArg (fun e : V ≃ V => e x) h))
    have fG : Finite G := inferInstanceAs (Finite ((B ≃g B) × (A ≃g A)))
    have hpos : 0 < Nat.card (stabilizer G (rep i)) := Nat.card_pos
    rw [show Nat.card ((B ≃g B) × (A ≃g A)) = Nat.card G from rfl, ← osp (rep i),
      Nat.mul_div_cancel _ hpos]
  · have := sumDecomp ℕ (fun _ => 1) (fun _ _ => rfl)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at this
    rw [← this, Fintype.card_perm]
  · intro M _ f hf
    exact sumDecomp M f hf
