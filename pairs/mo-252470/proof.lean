import OMAStatements.S_mo_252470

theorem OMA.solution : type_of% @OMA.S_mo_252470.main := by
  intro X T _ _ J g F hJ hg hiso hpos halt htype a
  constructor
  · intro h x u hu
    have hgu := hpos x u hu
    rw [h, hiso, div_eq_iff hgu.ne']
  · intro h x u v
    have hF : ∀ w : T x, F x w (J x w) = a * g x w w := by
      intro w
      by_cases hw : w = 0
      · rw [hw]; simp
      · have := h x w hw
        rw [div_eq_iff (hpos x w hw).ne'] at this
        exact this
    have hgJ : ∀ w : T x, g x (J x w) (J x w) = g x w w := fun w => hiso x w w
    have hanti : ∀ p q : T x, g x (J x p) q = - g x (J x q) p := by
      intro p q
      have h1 := hiso x (J x p) q
      rw [hJ, map_neg, LinearMap.neg_apply] at h1
      rw [hg x p (J x q)] at h1
      linarith
    have key : ∀ p q : T x, F x p (J x q) = a * g x p q := by
      intro p q
      have hs := hF (p + q)
      simp only [map_add, LinearMap.add_apply] at hs
      rw [hF p, hF q] at hs
      have e1 : F x q (J x p) = F x p (J x q) := by
        have := htype x q (J x p)
        rw [hJ, map_neg] at this
        rw [← this, halt]
        simp
      rw [e1, hg x q p] at hs
      linarith
    have := key u (-(J x v))
    rw [map_neg, hJ, neg_neg] at this
    rw [this, hanti u v, map_neg, hg x u (J x v)]
