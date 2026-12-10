import OMAStatements.S_mo_190603

open CategoryTheory OMA.S_mo_190603

theorem OMA.solution : type_of% @OMA.S_mo_190603.main := by
  intro C _ J G P act hcomm hone hassoc hnat htors hloc hglue hsep
  have hcancel : ∀ Y (p : P.obj (Opposite.op Y)) g h, act Y p g = act Y p h → g = h :=
    fun Y p g h e => (htors Y p (act Y p g)).unique rfl e.symm
  have hGc : ∀ {X Y Z : C} (f : Y ⟶ X) (r : Z ⟶ Y) (g : G.obj (Opposite.op X)),
      G.map (r ≫ f).op g = G.map r.op (G.map f.op g) := by intros; simp
  -- forward map
  let fwd : ∀ X : C, G.obj (Opposite.op X) → EquivariantPerm P G X act := fun X g =>
    ⟨fun Y f =>
      { toFun := fun p => act Y p (G.map f.op g)
        invFun := fun p => act Y p (G.map f.op g)⁻¹
        left_inv := fun p => by simp only [hassoc, mul_inv_cancel, hone]
        right_inv := fun p => by simp only [hassoc, inv_mul_cancel, hone] },
     fun Y Z f r p => by
       simp only [Equiv.coe_fn_mk]
       rw [hnat, hGc],
     fun Y f p h => by
       simp only [Equiv.coe_fn_mk]
       rw [hassoc, hassoc, hcomm]⟩
  have hfwd : ∀ X g Y (f : Y ⟶ X) p, (fwd X g).val Y f p = act Y p (G.map f.op g) :=
    fun _ _ _ _ _ => rfl
  have hinj : ∀ X, Function.Injective (fwd X) := by
    intro X g h hgh
    obtain ⟨S, hS, hne⟩ := hloc X
    have hloc_eq : ∀ (Z : C) (r : Z ⟶ X), S r → G.map r.op g = G.map r.op h := by
      intro Z r hr
      obtain ⟨p⟩ := hne Z r hr
      apply hcancel Z p
      rw [← hfwd, ← hfwd, hgh]
    obtain ⟨g0, -, huniq⟩ := hglue X S hS (fun Z r _ => G.map r.op g)
      (fun Z W r t _ _ => (hGc r t g).symm)
    have e1 := huniq g (fun _ _ _ => rfl)
    have e2 := huniq h (fun Z r hr => (hloc_eq Z r hr).symm)
    rw [e1, e2]
  have hsurj : ∀ X, Function.Surjective (fwd X) := by
    intro X F
    -- local coefficient at a point
    let γ : ∀ (Z : C) (r : Z ⟶ X), P.obj (Opposite.op Z) → G.obj (Opposite.op Z) :=
      fun Z r p => Classical.choose (htors Z p (F.val Z r p))
    have hγ : ∀ Z r p, act Z p (γ Z r p) = F.val Z r p :=
      fun Z r p => (Classical.choose_spec (htors Z p (F.val Z r p))).1
    have hind : ∀ Z (r : Z ⟶ X) p p', γ Z r p = γ Z r p' := by
      intro Z r p p'
      obtain ⟨h, hh, -⟩ := htors Z p p'
      apply hcancel Z p'
      rw [hγ, ← hh, F.2.2, ← hγ Z r p, hassoc, hassoc, hcomm]
    have hnatγ : ∀ (Z W : C) (r : Z ⟶ X) (t : W ⟶ Z) p,
        G.map t.op (γ Z r p) = γ W (t ≫ r) (P.map t.op p) := by
      intro Z W r t p
      apply hcancel W (P.map t.op p)
      rw [hγ, ← hnat, hγ, F.2.1]
    obtain ⟨S, hS, hne⟩ := hloc X
    let a : ∀ (Z : C) (r : Z ⟶ X), S r → G.obj (Opposite.op Z) :=
      fun Z r hr => γ Z r (Classical.choice (hne Z r hr))
    have hcompat : ∀ (Z W : C) (r : Z ⟶ X) (t : W ⟶ Z) (hr : S r) (ht : S (t ≫ r)),
        G.map t.op (a Z r hr) = a W (t ≫ r) ht := by
      intro Z W r t hr ht
      simp only [a]
      rw [hnatγ, hind]
    obtain ⟨g0, hg0, -⟩ := hglue X S hS a hcompat
    refine ⟨g0, ?_⟩
    apply Subtype.ext
    funext Y f
    apply Equiv.ext
    intro p
    show act Y p (G.map f.op g0) = F.val Y f p
    apply hsep Y (S.pullback f) (J.pullback_stable f hS)
    intro Z r hr
    rw [hnat, ← hGc, hg0 Z (r ≫ f) hr, F.2.1]
    simp only [a]
    rw [hind Z (r ≫ f) _ (P.map r.op p), hγ]
  refine ⟨fun X => Equiv.ofBijective (fwd X) ⟨hinj X, hsurj X⟩, ?_⟩
  intro X Y r Z f g h p
  refine ⟨rfl, ?_, ?_⟩
  · show act Z p (G.map (f ≫ r).op g) = act Z p (G.map f.op (G.map r.op g))
    rw [hGc]
  · show act Z p (G.map (f ≫ r).op (g * h)) =
      act Z (act Z p (G.map (f ≫ r).op h)) (G.map (f ≫ r).op g)
    rw [hassoc, map_mul, hcomm]
