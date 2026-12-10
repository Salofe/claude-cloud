import OMAStatements.S_mo_413523

namespace OMA.Helpers

open OMA.S_mo_413523

/-- The `t`-th element strictly between `i` and `j`. -/
def mo413523Emb (n : ℕ) (i j : Fin (n + 1)) (t : Fin (j.val - i.val - 1)) : Fin (n + 1) :=
  ⟨i.val + 1 + t.val, by have := t.isLt; have := j.isLt; omega⟩

theorem mo413523Emb_inj (n : ℕ) (i j : Fin (n + 1)) :
    Function.Injective (mo413523Emb n i j) := by
  intro a b h
  simp only [mo413523Emb, Fin.ext_iff] at h
  exact Fin.ext (by omega)

theorem mo413523_between (n : ℕ) (i j k : Fin (n + 1)) (h1 : i.val < k.val) (h2 : k.val < j.val) :
    ∃ t, mo413523Emb n i j t = k :=
  ⟨⟨k.val - i.val - 1, by omega⟩, Fin.ext (by simp only [mo413523Emb]; omega)⟩

theorem mo413523Emb_ne_left (n : ℕ) (i j : Fin (n + 1)) (t) : mo413523Emb n i j t ≠ i := by
  intro h; simp only [mo413523Emb, Fin.ext_iff] at h; omega

theorem mo413523Emb_ne_right (n : ℕ) (i j : Fin (n + 1)) (t) : mo413523Emb n i j t ≠ j := by
  intro h; have := t.isLt; simp only [mo413523Emb, Fin.ext_iff] at h; omega

theorem mo413523_cases (n : ℕ) (i j : Fin (n + 1)) (I : P n i j) (k : Fin (n + 1)) (hk : k ∈ I.1) :
    k = i ∨ k = j ∨ ∃ t, mo413523Emb n i j t = k := by
  obtain ⟨h1, h2⟩ := I.2.2.2 k hk
  rcases Nat.lt_or_ge i.val k.val with a | a
  · rcases Nat.lt_or_ge k.val j.val with b | b
    · exact Or.inr (Or.inr (mo413523_between n i j k a b))
    · exact Or.inr (Or.inl (le_antisymm h2 (Fin.le_iff_val_le_val.mpr b)))
  · exact Or.inl (le_antisymm (Fin.le_iff_val_le_val.mpr a) h1)

def mo413523Inv (n : ℕ) (i j : Fin (n + 1)) (hij : i ≤ j) (f : Fin (j.val - i.val - 1) → Bool) :
    P n i j :=
  ⟨insert i (insert j ((Finset.univ.filter (fun t => f t = true)).map
      ⟨mo413523Emb n i j, mo413523Emb_inj n i j⟩)), by
    refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hk
    rcases hk with rfl | rfl | ⟨t, -, rfl⟩
    · exact ⟨le_refl _, hij⟩
    · exact ⟨hij, le_refl _⟩
    · have := t.isLt
      refine ⟨Fin.le_iff_val_le_val.mpr ?_, Fin.le_iff_val_le_val.mpr ?_⟩ <;>
        simp only [mo413523Emb] <;> omega⟩

theorem mo413523_mem_inv (n : ℕ) (i j : Fin (n + 1)) (hij : i ≤ j) (f) (t) :
    mo413523Emb n i j t ∈ (mo413523Inv n i j hij f).1 ↔ f t = true := by
  simp only [mo413523Inv, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.Embedding.coeFn_mk, mo413523Emb_ne_left, mo413523Emb_ne_right, false_or]
  constructor
  · rintro ⟨s, hs, he⟩
    rwa [← mo413523Emb_inj n i j he]
  · intro h; exact ⟨t, h, rfl⟩

def mo413523Iso (n : ℕ) (i j : Fin (n + 1)) (hij : i ≤ j) :
    P n i j ≃o (Fin (j.val - i.val - 1) → Bool) where
  toFun I := fun t => decide (mo413523Emb n i j t ∈ I.1)
  invFun f := mo413523Inv n i j hij f
  left_inv I := by
    apply Subtype.ext
    ext k
    constructor
    · intro hk
      simp only [mo413523Inv, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, decide_eq_true_eq] at hk
      rcases hk with rfl | rfl | ⟨t, ht, rfl⟩
      · exact I.2.1
      · exact I.2.2.1
      · exact ht
    · intro hk
      rcases mo413523_cases n i j I k hk with rfl | rfl | ⟨t, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact (mo413523_mem_inv n i j hij _ t).mpr (by simpa using hk)
  right_inv f := by
    funext t
    simp only [mo413523_mem_inv, Bool.decide_eq_true]
  map_rel_iff' := by
    intro I J
    simp only [Equiv.coe_fn_mk]
    constructor
    · intro h
      change I.1 ⊆ J.1
      intro k hk
      rcases mo413523_cases n i j I k hk with rfl | rfl | ⟨t, rfl⟩
      · exact J.2.1
      · exact J.2.2.1
      · have := h t
        simp only [hk, decide_true] at this
        by_contra hc
        simp [hc] at this
        exact Bool.false_lt_true.not_ge this
    · intro h t
      have h' : I.1 ⊆ J.1 := h
      by_cases ht : mo413523Emb n i j t ∈ I.1
      · simp [ht, h' ht]
      · simp [ht]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_413523.main := by
  intro n i j hij
  exact ⟨OMA.Helpers.mo413523Iso n i j hij⟩
