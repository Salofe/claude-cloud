import OMAStatements.S_mo_407135

open Matrix OMA.S_mo_407135

theorem OMA.solution : type_of% @OMA.S_mo_407135.main := by
  intro n k m _ A S
  classical
  have hred : ∀ x i, red n m x i = ((x i : ℤ) : ZMod m) := fun _ _ => rfl
  have hsurj : Function.Surjective (red n m) := by
    intro z
    refine ⟨fun i => ((z i).cast : ℤ), ?_⟩
    funext i
    rw [hred]
    exact ZMod.intCast_zmod_cast (z i)
  have hred_mul : ∀ j x, red n m ((A j).mulVec x) =
      ((A j).map (Int.castRingHom (ZMod m))).mulVec (red n m x) := by
    intro j x
    funext i
    have := RingHom.map_mulVec (Int.castRingHom (ZMod m)) (A j) x i
    show (((A j).mulVec x i : ℤ) : ZMod m) =
      (((A j).map (Int.castRingHom (ZMod m))).mulVec (fun i => ((x i : ℤ) : ZMod m))) i
    simpa [Function.comp_def] using this
  have hcardG : Nat.card (Fin n → ZMod m) = m ^ n := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  constructor
  · rintro ⟨hidx, hstab⟩
    have hidx' : S.index = m := hidx
    have hker : ∀ x, red n m x = 0 → x ∈ S := by
      intro x hx
      have hdvd : ∀ i, (m : ℤ) ∣ x i := by
        intro i
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hred, hx]; rfl
      have hx' : x = S.index • (fun i => x i / (m : ℤ)) := by
        funext i
        rw [hidx', Pi.smul_apply, nsmul_eq_mul]
        exact (Int.mul_ediv_cancel' (hdvd i)).symm
      rw [hx']
      exact AddSubgroup.nsmul_index_mem S _
    have hcomap : ∀ x, x ∈ S ↔ red n m x ∈ S.map (red n m) := by
      intro x
      constructor
      · exact AddSubgroup.mem_map_of_mem _
      · rintro ⟨s, hs, he⟩
        have h1 : x - s ∈ S := hker _ (by rw [map_sub, he, sub_self])
        have := S.add_mem h1 hs
        simpa using this
    let T : Finset (Fin n → ZMod m) := Finset.univ.filter (fun z => z ∈ S.map (red n m))
    have hT : ∀ z, z ∈ T ↔ z ∈ S.map (red n m) := by simp [T]
    refine ⟨T, ⟨?_, fun x => by rw [hT]; exact hcomap x⟩, ?_⟩
    · unfold candidates
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_powerset.2 (Finset.subset_univ _), (hT 0).2 (AddSubgroup.zero_mem _),
        ?_, ?_, ?_⟩
      · intro x hx y hy
        rw [hT] at hx hy ⊢
        exact AddSubgroup.sub_mem _ hx hy
      · intro j x hx
        rw [hT] at hx ⊢
        obtain ⟨s, hs, rfl⟩ := hx
        rw [← hred_mul]
        exact AddSubgroup.mem_map_of_mem _ (hstab j s hs)
      · have hcm : (S.map (red n m)).comap (red n m) = S := by
          ext x; rw [AddSubgroup.mem_comap]; exact (hcomap x).symm
        have hind : (S.map (red n m)).index = m := by
          rw [← AddSubgroup.index_comap_of_surjective _ hsurj, hcm, hidx']
        have h1 := AddSubgroup.card_mul_index (S.map (red n m))
        have hTc : Nat.card (S.map (red n m)) = T.card := by
          rw [← Nat.card_eq_finsetCard]
          exact Nat.card_congr (Equiv.subtypeEquivRight (fun z => (hT z).symm))
        rw [hind, hTc, hcardG] at h1
        rw [mul_comm]; exact h1
    · rintro T' ⟨-, hT'⟩
      ext z
      obtain ⟨x, rfl⟩ := hsurj z
      rw [← hT', hcomap, hT]
  · rintro ⟨T, ⟨hcand, hST⟩, -⟩
    unfold candidates at hcand
    rw [Finset.mem_filter] at hcand
    obtain ⟨-, h0, hsub, hstab, hcard⟩ := hcand
    let H : AddSubgroup (Fin n → ZMod m) :=
      { carrier := {z | z ∈ T}
        add_mem' := fun {a b} ha hb => by
          have := hsub _ ha _ (hsub _ h0 _ hb)
          simpa using this
        zero_mem' := h0
        neg_mem' := fun {a} ha => by
          have := hsub _ h0 _ ha
          simpa using this }
    have hSH : S = H.comap (red n m) := by
      ext x; exact hST x
    constructor
    · show S.index = m
      rw [hSH, AddSubgroup.index_comap_of_surjective _ hsurj]
      have h1 := AddSubgroup.card_mul_index H
      have hHc : Nat.card H = T.card := by
        rw [← Nat.card_eq_finsetCard]; rfl
      rw [hHc, hcardG, ← hcard] at h1
      have hpos : 0 < T.card := Finset.card_pos.2 ⟨0, h0⟩
      rw [mul_comm] at h1
      exact Nat.eq_of_mul_eq_mul_right hpos h1
    · intro j x hx
      rw [hST] at hx ⊢
      rw [hred_mul]
      exact hstab j _ hx
