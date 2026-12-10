import OMAStatements.S_mo_272376

open OMA.S_mo_272376

namespace OMA.Helpers

theorem ideals272376_cardW (r s : ℕ) :
    Nat.card (Word r s) = ∑ d ∈ Finset.Ico 2 s, r ^ d := by
  rw [Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  exact Finset.sum_coe_sort (Finset.Ico 2 s) (fun d => r ^ d)

theorem ideals272376_finSub (K : Type) [Field K] [Finite K] (r s : ℕ) :
    Finite (Submodule K (Word r s → K)) :=
  Finite.of_injective (fun U : Submodule K (Word r s → K) => (U : Set (Word r s → K)))
    SetLike.coe_injective

theorem ideals272376_upper (K : Type) [Field K] [Finite K] (r s : ℕ) :
    Nat.card (Submodule K (Word r s → K)) ≤
      Nat.card K ^ ((∑ d ∈ Finset.Ico 2 s, r ^ d) ^ 2) := by
  set N := ∑ d ∈ Finset.Ico 2 s, r ^ d
  have hfr : ∀ U : Submodule K (Word r s → K), Module.finrank K U ≤ N := by
    intro U
    refine (Submodule.finrank_le U).trans ?_
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, ideals272376_cardW]
  let F : (Fin N → (Word r s → K)) → Submodule K (Word r s → K) :=
    fun g => Submodule.span K (Set.range g)
  have hsurj : Function.Surjective F := by
    intro U
    let b := Module.finBasis K U
    let g : Fin N → (Word r s → K) := fun i =>
      if h : i.val < Module.finrank K U then (b ⟨i.val, h⟩ : Word r s → K) else 0
    refine ⟨g, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [g]
      split_ifs
      · exact (b _).2
      · exact U.zero_mem
    · intro u hu
      have h1 : (⟨u, hu⟩ : U) ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
      have h2 := Submodule.mem_map_of_mem (f := U.subtype) h1
      rw [Submodule.map_span] at h2
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨⟨k.val, lt_of_lt_of_le k.2 (hfr U)⟩, ?_⟩
      simp [g, k.2]
  have : Finite (Fin N → (Word r s → K)) := inferInstance
  calc Nat.card (Submodule K (Word r s → K)) ≤ Nat.card (Fin N → (Word r s → K)) :=
        Nat.card_le_card_of_surjective F hsurj
    _ = Nat.card K ^ (N ^ 2) := by
        rw [Nat.card_fun, Nat.card_fun, ideals272376_cardW, Nat.card_eq_fintype_card (α := Fin N),
          Fintype.card_fin, ← pow_mul, sq]

def ideals272376_top (r s : ℕ) (hs : 3 ≤ s) (t : Fin (s - 1) → Fin r) : Word r s :=
  ⟨⟨s - 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩, t⟩

theorem ideals272376_top_inj (r s : ℕ) (hs : 3 ≤ s) : Function.Injective (ideals272376_top r s hs) := by
  intro t t' h
  exact eq_of_heq (Sigma.mk.inj h).2

def ideals272376_sub (K : Type) [Field K] (r s : ℕ) (hs : 3 ≤ s) (T : Set (Fin (s - 1) → Fin r)) :
    Submodule K (Word r s → K) where
  carrier := {f | ∀ w, f w ≠ 0 → ∃ t ∈ T, w = ideals272376_top r s hs t}
  zero_mem' := by intro w h; exact absurd rfl h
  add_mem' := by
    intro f g hf hg w h
    by_cases h1 : f w = 0
    · have : g w ≠ 0 := by intro h2; apply h; simp [h1, h2]
      exact hg w this
    · exact hf w h1
  smul_mem' := by
    intro c f hf w h
    apply hf w
    intro h1; apply h; simp [h1]

theorem ideals272376_deg (r s : ℕ) (hs : 3 ≤ s) (T : Set (Fin (s - 1) → Fin r))
    (w : Word r s) (t : Fin (s - 1) → Fin r) (ht : w = ideals272376_top r s hs t) : w.1.val = s - 1 := by
  subst ht; rfl

theorem ideals272376_stable (K : Type) [Field K] (r s : ℕ) (hs : 3 ≤ s)
    (T : Set (Fin (s - 1) → Fin r)) (a : Fin r) (f : Word r s → K)
    (hf : f ∈ ideals272376_sub K r s hs T) :
    leftShift a f ∈ ideals272376_sub K r s hs T ∧ rightShift a f ∈ ideals272376_sub K r s hs T := by
  have hw : ∀ w : Word r s, w.1.val < s := fun w => (Finset.mem_Ico.mp w.1.property).2
  constructor
  · intro w hne
    exfalso
    apply hne
    unfold leftShift
    split_ifs with h1 h2
    · by_contra hz
      obtain ⟨t, _, ht⟩ := hf _ hz
      have := ideals272376_deg r s hs T _ t ht
      simp only at this
      have := hw w
      omega
    · rfl
    · rfl
  · intro w hne
    exfalso
    apply hne
    unfold rightShift
    split_ifs with h1 h2
    · by_contra hz
      obtain ⟨t, _, ht⟩ := hf _ hz
      have := ideals272376_deg r s hs T _ t ht
      simp only at this
      have := hw w
      omega
    · rfl
    · rfl

theorem ideals272376_mem_iff (K : Type) [Field K] (r s : ℕ) (hs : 3 ≤ s)
    (T : Set (Fin (s - 1) → Fin r)) (t : Fin (s - 1) → Fin r) :
    t ∈ T ↔ Pi.single (ideals272376_top r s hs t) (1 : K) ∈ ideals272376_sub K r s hs T := by
  constructor
  · intro ht w hw
    refine ⟨t, ht, ?_⟩
    by_contra hne
    exact hw (Pi.single_eq_of_ne hne 1)
  · intro h
    obtain ⟨t', ht', he⟩ := h (ideals272376_top r s hs t) (by simp)
    rw [ideals272376_top_inj r s hs he]; exact ht'

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_272376.main := by
  intro K _ _ r s hs
  have := OMA.Helpers.ideals272376_finSub K r s
  have : Finite (Ideals K r s) := Subtype.finite
  constructor
  · let Φ : Set (Fin (s - 1) → Fin r) → Ideals K r s := fun T =>
      ⟨OMA.Helpers.ideals272376_sub K r s hs T,
        fun a f hf => OMA.Helpers.ideals272376_stable K r s hs T a f hf⟩
    have hΦ : Function.Injective Φ := by
      intro T T' h
      have h' : OMA.Helpers.ideals272376_sub K r s hs T = OMA.Helpers.ideals272376_sub K r s hs T' :=
        congrArg Subtype.val h
      ext t
      rw [OMA.Helpers.ideals272376_mem_iff K r s hs T, OMA.Helpers.ideals272376_mem_iff K r s hs T', h']
    have := Nat.card_le_card_of_injective Φ hΦ
    rw [Nat.card_eq_fintype_card (α := Set (Fin (s - 1) → Fin r)), Fintype.card_set,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
    exact this
  · calc Nat.card (Ideals K r s) ≤ Nat.card (Submodule K (Word r s → K)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ ≤ _ := OMA.Helpers.ideals272376_upper K r s
