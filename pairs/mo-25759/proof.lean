import OMAStatements.S_mo_25759

namespace OMA.Helpers

theorem mo25759_logistic {a b : ℝ} (h : 1 / (1 + Real.exp a) = 1 / (1 + Real.exp b)) : a = b := by
  have ha : 0 < 1 + Real.exp a := by positivity
  have hb : 0 < 1 + Real.exp b := by positivity
  rw [div_eq_div_iff ha.ne' hb.ne'] at h
  exact Real.exp_injective (by linarith)

theorem mo25759_walk {V : Type} (G : SimpleGraph V) (s t : V → ℝ)
    (h : ∀ ⦃u v⦄, G.Adj u v → s v - s u = t v - t u) :
    ∀ {a b : V} (w : G.Walk a b), s a - s b = t a - t b := by
  intro a b w
  induction w with
  | nil => simp
  | cons hadj _ ih =>
    have := h hadj
    linarith

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_25759.main := by
  intro V G x y
  classical
  constructor
  · rintro ⟨w⟩ s t hst
    exact OMA.Helpers.mo25759_walk G s t
      (fun u v huv => OMA.Helpers.mo25759_logistic (hst huv)) w
  · intro h
    by_contra hr
    let s : V → ℝ := fun v => if G.Reachable x v then 1 else 0
    have hedge : ∀ ⦃u v⦄, G.Adj u v →
        1 / (1 + Real.exp (s v - s u)) = 1 / (1 + Real.exp ((fun _ => (0 : ℝ)) v - (fun _ => (0 : ℝ)) u)) := by
      intro u v huv
      have hiff : G.Reachable x u ↔ G.Reachable x v :=
        ⟨fun hu => hu.trans huv.reachable, fun hv => hv.trans huv.symm.reachable⟩
      have : s v = s u := by
        simp only [s]
        by_cases hu : G.Reachable x u
        · simp [hu, hiff.mp hu]
        · simp [hu, mt hiff.mpr hu]
      rw [this, sub_self]
      simp
    have := h s (fun _ => 0) hedge
    simp only [s, SimpleGraph.Reachable.refl, if_true, hr, if_false] at this
    norm_num at this
