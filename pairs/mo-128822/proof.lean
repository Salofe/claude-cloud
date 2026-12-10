import OMAStatements.S_mo_128822

namespace OMA.Helpers

theorem mo128822_dvd (G X : Type*) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (w : X → ℤ) (hfree : ∀ p : X, Function.Injective (fun g : G => g • p))
    (hinv : ∀ (g : G) (p : X), w (g • p) = w p) :
    (Fintype.card G : ℤ) ∣ ∑ p, w p := by
  classical
  let Q := MulAction.orbitRel.Quotient G X
  let _ : Fintype Q := Fintype.ofFinite Q
  let f : G × Q → X := fun gq => gq.1 • gq.2.out
  have hq : ∀ (g : G) (q : Q), (Quotient.mk _ (g • q.out) : Q) = q := by
    intro g q
    conv_rhs => rw [← Quotient.out_eq q]
    apply Quotient.sound
    exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit q.out g)
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨g, q⟩ ⟨g', q'⟩ h
      have hqq : q = q' := by
        have e1 := hq g q
        have e2 := hq g' q'
        simp only [f] at h
        rw [h] at e1
        rw [← e1, e2]
      subst hqq
      simp only [f] at h
      have := hfree q.out h
      rw [this]
    · intro p
      have hmem : (Quotient.mk _ p : Q).out ∈ MulAction.orbit G p := by
        exact MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq _))
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hmem
      refine ⟨(g⁻¹, Quotient.mk _ p), ?_⟩
      simp only [f]
      rw [← hg, inv_smul_smul]
  rw [← Fintype.sum_bijective f hbij (fun gq => w (f gq)) w (fun _ => rfl)]
  simp only [f, hinv]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact Dvd.intro _ rfl

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_128822.main := by
  intro G I _ _ A P _ _ w hA hfree hinv i j
  rw [hA i j]
  exact OMA.Helpers.mo128822_dvd G (P i j) (w i j) (hfree i j) (hinv i j)
