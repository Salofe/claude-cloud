import OMAStatements.S_mo_143143

namespace OMA.Helpers

theorem mo143143_normal {G : Type*} [Group G] (K : Subgroup G) (h : K ≤ Subgroup.center G) :
    K.Normal := by
  refine ⟨fun n hn g => ?_⟩
  have hc := Subgroup.mem_center_iff.mp (h hn) g
  rw [hc, mul_assoc, mul_inv_cancel, mul_one]
  exact hn

theorem mo143143_main (p : ℕ) (hp : p.Prime) (G : Type*) [Group G] :
    (Finite G ∧ Nontrivial G ∧ IsPGroup p G) ↔ ∃ (K : Subgroup G) (_ : K.Normal),
      K ≤ Subgroup.center G ∧ Nat.card K = p ∧ Finite (G ⧸ K) ∧ IsPGroup p (G ⧸ K) := by
  have hf : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨hfin, hnt, hG⟩
    have hZ : Nontrivial (Subgroup.center G) := hG.center_nontrivial
    have hZp : IsPGroup p (Subgroup.center G) := hG.to_subgroup _
    obtain ⟨n, hn0, hn⟩ := hZp.nontrivial_iff_card.mp hZ
    let _ := Fintype.ofFinite (Subgroup.center G)
    have hdvd : p ∣ Fintype.card (Subgroup.center G) := by
      rw [Fintype.card_eq_nat_card, hn]
      exact dvd_pow_self p (by omega)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hdvd
    let K := Subgroup.zpowers (x : G)
    have hKle : K ≤ Subgroup.center G := (Subgroup.zpowers_le).mpr x.2
    have hKn : K.Normal := mo143143_normal K hKle
    refine ⟨K, hKn, hKle, ?_, inferInstance, hG.to_quotient K⟩
    rw [Nat.card_zpowers, Subgroup.orderOf_coe]
    exact hx
  · rintro ⟨K, hKn, -, hK, hQf, hQ⟩
    have hKf : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact hp.ne_zero)
    have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup K
    have hQne : Nat.card (G ⧸ K) ≠ 0 := Nat.card_pos.ne'
    have hGf : Finite G := Nat.finite_of_card_ne_zero (by
      rw [hcard, hK]; exact Nat.mul_ne_zero hQne hp.ne_zero)
    refine ⟨hGf, ?_, ?_⟩
    · have : 1 < Nat.card G := by
        rw [hcard, hK]
        have := Nat.pos_of_ne_zero hQne
        have := hp.one_lt
        nlinarith
      exact Finite.one_lt_card_iff_nontrivial.mp this
    · obtain ⟨m, hm⟩ := (IsPGroup.iff_card).mp hQ
      exact IsPGroup.of_card (n := m + 1) (by rw [hcard, hm, hK, pow_succ])

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_143143.main := by
  intro p hp G _
  exact OMA.Helpers.mo143143_main p hp G
