import OMAStatements.S_mo_446913
import Mathlib

open unitInterval Topology in
theorem OMA.solution : type_of% @OMA.S_mo_446913.main := by
  intro X Y _ _ n hn x y q hq hb hfib f g hf hg heq
  let Q : GenLoop (Fin n) X x := ⟨q, hb⟩
  have h1 := congrFun heq (Quotient.mk _ Q)
  simp only [OMA.S_mo_446913.induced, Quotient.map_mk] at h1
  obtain ⟨H⟩ := Quotient.exact h1
  have hsurj := hq.surjective
  let pre : X → (Fin n → I) := fun w => Classical.choose (hsurj w)
  have hpre : ∀ w, q (pre w) = w := fun w => Classical.choose_spec (hsurj w)
  let G : I × X → Y := fun p => H (p.1, pre p.2)
  have hG : ∀ t z, G (t, q z) = H (t, z) := by
    intro t z
    show H (t, pre (q z)) = H (t, z)
    rcases hfib _ _ (hpre (q z)) with h | ⟨h1, h2⟩
    · rw [h]
    · rw [H.eq_fst t h1, H.eq_fst t h2]
      simp only [ContinuousMap.comp_apply]
      show f (q (pre (q z))) = f (q z)
      rw [hpre]
  have hGc : Continuous G := by
    apply hq.continuous_lift_prod_right
    have : (fun p : I × (Fin n → I) => G (p.1, q p.2)) = fun p => H p := by
      funext p; exact hG p.1 p.2
    rw [this]; exact H.continuous
  refine ⟨{ toFun := G, continuous_toFun := hGc, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro w
    obtain ⟨z, rfl⟩ := hsurj w
    rw [hG]
    exact H.apply_zero z
  · intro w
    obtain ⟨z, rfl⟩ := hsurj w
    rw [hG]
    exact H.apply_one z
