import OMAStatements.S_mo_499664

namespace OMA.Helpers

theorem mo499664_card (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] : Fintype.card F = p ^ Nat.card (F ≃+* F) := by
  have e : (F ≃+* F) ≃ (F ≃ₐ[ZMod p] F) :=
    { toFun := fun f => AlgEquiv.ofRingEquiv (f := f) (fun x => by
          have := RingHom.ext_zmod ((f : F →+* F).comp (algebraMap (ZMod p) F))
            (algebraMap (ZMod p) F)
          exact RingHom.congr_fun this x)
      invFun := fun f => f.toRingEquiv
      left_inv := fun f => by ext; rfl
      right_inv := fun f => by ext; rfl }
  rw [Nat.card_congr e, IsGalois.card_aut_eq_finrank,
    Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_499664.main := by
  intro p _ K L _ _ _ _ _ _
  refine ⟨OMA.Helpers.mo499664_card p K, ⟨fun ⟨g⟩ => ?_, fun ⟨e⟩ => ?_⟩⟩
  · refine ⟨FiniteField.ringEquivOfCardEq ?_⟩
    rw [OMA.Helpers.mo499664_card p K, OMA.Helpers.mo499664_card p L,
      Nat.card_congr g.toEquiv]
  · refine ⟨{
      toFun := fun σ => (e.symm.trans σ).trans e
      invFun := fun τ => (e.trans τ).trans e.symm
      left_inv := fun σ => by ext x; simp
      right_inv := fun τ => by ext x; simp
      map_mul' := fun σ τ => by ext x; simp [RingAut.mul_apply] }⟩
