import OMAStatements.S_mo_389628

namespace OMA.Helpers
open CategoryTheory OMA.S_mo_389628

universe u v w

theorem tc389628_cancel {A B : Cat.{v,u}} (Φ : A ⥤ B) (Ψ : B ⥤ A) (h : Φ ⋙ Ψ = 𝟭 A)
    {P : Cat.{v,u}} (x y : P ⥤ A) (hxy : x ⋙ Φ = y ⋙ Φ) : x = y := by
  have h2 := congrArg (· ⋙ Ψ) hxy
  simp only [Functor.assoc, h, Functor.comp_id] at h2
  exact h2

theorem tc389628_pre {X : Type w} (M : Two.{u,v,w} X) {P : Cat.{v,u}} {x y z : X}
    (a : M.H x y) (f : P ⥤ M.H y z) : f ⋙ pre M a = m M (K a) f := rfl

theorem tc389628_post {X : Type w} (M : Two.{u,v,w} X) {P : Cat.{v,u}} {x y z : X}
    (b : M.H y z) (f : P ⥤ M.H x y) : f ⋙ post M b = m M f (K b) := rfl

end OMA.Helpers

open CategoryTheory OMA.S_mo_389628 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_389628.main := by
  intro X M q hL _ C D L R a b hpre hpost
  have hpre' : ∀ (c : C) (d : D), ∃ Ψ : M.H c.val d.val ⥤ M.H (L c).val d.val,
      pre M (z := d.val) (a c) ⋙ Ψ = 𝟭 _ ∧ Ψ ⋙ pre M (z := d.val) (a c) = 𝟭 _ :=
    fun c d => ⟨(inv (pre M (z := d.val) (a c)).toCatHom).toFunctor,
      congrArg Cat.Hom.toFunctor (IsIso.hom_inv_id (pre M (z := d.val) (a c)).toCatHom),
      congrArg Cat.Hom.toFunctor (IsIso.inv_hom_id (pre M (z := d.val) (a c)).toCatHom)⟩
  have hpost' : ∀ (c : C) (d : D), ∃ Ψ : M.H c.val d.val ⥤ M.H c.val (R d).val,
      post M (x := c.val) (b d) ⋙ Ψ = 𝟭 _ ∧ Ψ ⋙ post M (x := c.val) (b d) = 𝟭 _ :=
    fun c d => ⟨(inv (post M (x := c.val) (b d)).toCatHom).toFunctor,
      congrArg Cat.Hom.toFunctor (IsIso.hom_inv_id (post M (x := c.val) (b d)).toCatHom),
      congrArg Cat.Hom.toFunctor (IsIso.inv_hom_id (post M (x := c.val) (b d)).toCatHom)⟩
  choose preI hpreI1 hpreI2 using hpre'
  choose postI hpostI1 hpostI2 using hpost'
  let Fm : ∀ c c' : C, M.H c.val c'.val ⥤ M.H (L c).val (L c').val :=
    fun c c' => post M (a c') ⋙ preI c (L c')
  let Gm : ∀ d d' : D, M.H d.val d'.val ⥤ M.H (R d).val (R d').val :=
    fun d d' => pre M (b d) ⋙ postI (R d) d'
  have hF : ∀ {P : Cat} (c c' : C) (f : P ⥤ M.H c.val c'.val),
      f ⋙ Fm c c' ⋙ pre M (a c) = m M f (K (a c')) := by
    intro P c c' f
    simp only [Fm, Functor.assoc, hpreI2, Functor.comp_id]
    rfl
  have hG : ∀ {P : Cat} (d d' : D) (g : P ⥤ M.H d.val d'.val),
      g ⋙ Gm d d' ⋙ post M (b d') = m M (K (b d)) g := by
    intro P d d' g
    simp only [Gm, Functor.assoc, hpostI2, Functor.comp_id]
    rfl
  let E : ∀ (c : C) (d : D), M.H (L c).val d.val ⥤ M.H c.val (R d).val :=
    fun c d => pre M (a c) ⋙ postI c d
  have hE : ∀ {P : Cat} (c : C) (d : D) (h : P ⥤ M.H (L c).val d.val),
      h ⋙ E c d ⋙ post M (b d) = m M (K (a c)) h := by
    intro P c d h
    simp only [E, Functor.assoc, hpostI2, Functor.comp_id]
    rfl
  refine ⟨⟨⟨Fm, ?_, ?_⟩, ⟨Gm, ?_, ?_⟩,
    fun c d => ⟨(E c d).toCatHom, (post M (b d) ⋙ preI c d).toCatHom, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro P c
    apply tc389628_cancel (pre M (a c)) (preI c (L c)) (hpreI1 c (L c))
    rw [Functor.assoc, hF, tc389628_pre, hL.l, hL.r]
  · intro P c c' c'' f g
    apply tc389628_cancel (pre M (a c)) (preI c (L c'')) (hpreI1 c (L c''))
    rw [Functor.assoc, hF, tc389628_pre, ← hL.assoc, ← tc389628_pre, Functor.assoc, hF,
      hL.assoc, hL.assoc f (K (a c')) (g ⋙ Fm c' c''), ← tc389628_pre M (a c') (g ⋙ Fm c' c''),
      Functor.assoc, hF]
  · intro P d
    apply tc389628_cancel (post M (b d)) (postI (R d) d) (hpostI1 (R d) d)
    rw [Functor.assoc, hG, tc389628_post, hL.l, hL.r]
  · intro P d d' d'' f g
    apply tc389628_cancel (post M (b d'')) (postI (R d) d'') (hpostI1 (R d) d'')
    rw [Functor.assoc, hG, tc389628_post, hL.assoc, ← tc389628_post, Functor.assoc, hG,
      ← hL.assoc, ← hL.assoc (f ⋙ Gm d d') (K (b d')) g, ← tc389628_post M (b d') (f ⋙ Gm d d'),
      Functor.assoc, hG]
  · apply Cat.Hom.ext
    change (pre M (a c) ⋙ postI c d) ⋙ (post M (b d) ⋙ preI c d) = 𝟭 _
    simp only [Functor.assoc]
    rw [← Functor.assoc (postI c d), hpostI2, Functor.id_comp, hpreI1]
  · apply Cat.Hom.ext
    change (post M (b d) ⋙ preI c d) ⋙ (pre M (a c) ⋙ postI c d) = 𝟭 _
    simp only [Functor.assoc]
    rw [← Functor.assoc (preI c d), hpreI2, Functor.id_comp, hpostI1]
  · intro P c c' d f h
    apply tc389628_cancel (post M (b d)) (postI c d) (hpostI1 c d)
    show (m M (f ⋙ Fm c c') h ⋙ E c d) ⋙ post M (b d) = m M f (h ⋙ E c' d) ⋙ post M (b d)
    rw [Functor.assoc, hE, tc389628_post, hL.assoc, ← tc389628_post, Functor.assoc, hE,
      ← hL.assoc, ← tc389628_pre, Functor.assoc, hF, hL.assoc]
  · intro P c d d' h g
    apply tc389628_cancel (post M (b d')) (postI c d') (hpostI1 c d')
    show (m M h g ⋙ E c d') ⋙ post M (b d') = m M (h ⋙ E c d) (g ⋙ Gm d d') ⋙ post M (b d')
    rw [Functor.assoc, hE, tc389628_post, hL.assoc, ← tc389628_post, Functor.assoc, hG,
      ← hL.assoc, ← hL.assoc (h ⋙ E c d) (K (b d)) g, ← tc389628_post M (b d) (h ⋙ E c d),
      Functor.assoc, hE]
