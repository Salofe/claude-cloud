import OMAStatements.S_mo_499982

/-!
Proof for the MO 499982 statement (CapturedKiller numbers).

* Upper bound: in a connected graph on `N` vertices every sample `W` with `N - 1 ≤ |W|` misses at
  most one vertex, so of two distinct vertices `w ≠ x` one lies in `W`; the distance to it (zero
  for itself, positive for the other) separates them. Hence `capturedKiller G ≤ N - 1`.
* The bound is attained: on `Fin N` take the edges `0 - 2`, `1 - 2` and `i - (i + 1)` for
  `i ≥ 2` (maximum degree 3). Swapping `0` and `1` is a graph automorphism, so `0` and `1` have
  the same distance to every other vertex, and the sample of the other `N - 2` vertices does not
  separate them. Hence `capturedKiller = N - 1`.
-/

namespace OMA.Helpers

open OMA.S_mo_499982 SimpleGraph

/-- Distances do not increase under a graph homomorphism of a connected graph into itself. -/
theorem mo499982_dist_hom {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (f : G →g G)
    (a b : V) : G.dist (f a) (f b) ≤ G.dist a b := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
  calc G.dist (f a) (f b) ≤ (p.map f).length := dist_le _
    _ = G.dist a b := by rw [Walk.length_map, hp]

theorem mo499982_mem {N : ℕ} (G : SimpleGraph (Fin N)) (hG : G.Connected) :
    ∀ W : Finset (Fin N), N - 1 ≤ W.card → ∀ x : Fin N, suspects G x W = {x} := by
  intro W hW x
  ext w
  simp only [suspects, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hwx
    by_cases hwW : w ∈ W
    · have := h w hwW
      rw [dist_self] at this
      exact hwx ((hG.dist_eq_zero_iff.1 this.symm).symm)
    · by_cases hxW : x ∈ W
      · have := h x hxW
        rw [dist_self] at this
        exact hwx (hG.dist_eq_zero_iff.1 this)
      · have hsub : W ⊆ (Finset.univ.erase w).erase x := by
          intro v hv
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => hxW (h ▸ hv), fun h => hwW (h ▸ hv)⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (by simp [Ne.symm hwx]), Finset.card_erase_of_mem (by simp),
          Finset.card_univ, Fintype.card_fin] at hc
        have hN : 2 ≤ N := by
          have : w.val ≠ x.val := fun h => hwx (Fin.ext h)
          have := w.isLt
          have := x.isLt
          omega
        omega
  · rintro rfl v _
    rfl

theorem mo499982_upper {N : ℕ} (G : SimpleGraph (Fin N)) (hG : G.Connected) :
    capturedKiller G ≤ N - 1 :=
  Nat.sInf_le (mo499982_mem G hG)

/-- The relation behind the witness graph. -/
def mo499982R (N : ℕ) (a b : Fin N) : Prop :=
  (a.val ≤ 1 ∧ b.val = 2) ∨ (2 ≤ a.val ∧ b.val = a.val + 1)

/-- The witness graph: `0 - 2`, `1 - 2`, and the path `2 - 3 - ... - (N - 1)`. -/
def mo499982G (N : ℕ) : SimpleGraph (Fin N) := SimpleGraph.fromRel (mo499982R N)

theorem mo499982G_adj {N : ℕ} (a b : Fin N) :
    (mo499982G N).Adj a b ↔
      (a.val ≤ 1 ∧ b.val = 2) ∨ (2 ≤ a.val ∧ b.val = a.val + 1) ∨
      (b.val ≤ 1 ∧ a.val = 2) ∨ (2 ≤ b.val ∧ a.val = b.val + 1) := by
  simp only [mo499982G, SimpleGraph.fromRel_adj, mo499982R]
  constructor
  · rintro ⟨_, h | h⟩ <;> tauto
  · intro h
    refine ⟨fun hab => ?_, ?_⟩
    · subst hab; omega
    · tauto

theorem mo499982G_connected {N : ℕ} (hN : 3 ≤ N) : (mo499982G N).Connected := by
  have two : ∀ i : Fin N, (mo499982G N).Reachable ⟨2, by omega⟩ i := by
    have hpath : ∀ k : ℕ, ∀ hk : k + 2 < N,
        (mo499982G N).Reachable ⟨2, by omega⟩ ⟨k + 2, hk⟩ := by
      intro k
      induction k with
      | zero => intro hk; rfl
      | succ k ih =>
        intro hk
        refine (ih (by omega)).trans (Adj.reachable ?_)
        rw [mo499982G_adj]
        exact Or.inr (Or.inl ⟨show 2 ≤ k + 2 by omega, show k + 1 + 2 = k + 2 + 1 by omega⟩)
    intro i
    by_cases hi : 2 ≤ i.val
    · have := hpath (i.val - 2) (by omega)
      have e : (⟨i.val - 2 + 2, by omega⟩ : Fin N) = i := Fin.ext (by simp; omega)
      rwa [e] at this
    · apply Adj.reachable
      rw [mo499982G_adj]
      exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  exact ⟨fun a b => (two a).symm.trans (two b)⟩

theorem mo499982G_degree {N : ℕ} (v : Fin N) :
    ((mo499982G N).neighborSet v).ncard ≤ 3 := by
  classical
  set T : Finset ℕ := if v.val ≤ 1 then {2} else if v.val = 2 then {0, 1, 3}
    else {v.val - 1, v.val + 1} with hT
  have hTc : T.card ≤ 3 := by
    rw [hT]
    split_ifs
    · simp
    · exact Finset.card_le_three
    · exact (Finset.card_le_two).trans (by norm_num)
  have hsub : (mo499982G N).neighborSet v ⊆ ↑(Finset.univ.filter (fun w : Fin N => w.val ∈ T)) := by
    intro w hw
    rw [SimpleGraph.mem_neighborSet, mo499982G_adj] at hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hT]
    split_ifs with h1 h2
    · simp only [Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  calc ((mo499982G N).neighborSet v).ncard
      ≤ (↑(Finset.univ.filter (fun w : Fin N => w.val ∈ T)) : Set (Fin N)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.univ.filter (fun w : Fin N => w.val ∈ T)).card := Set.ncard_coe_finset _
    _ ≤ T.card := by
        refine Finset.card_le_card_of_injOn (fun w => w.val) (fun w hw => ?_) ?_
        · simpa using hw
        · intro a _ b _ h
          exact Fin.ext h
    _ ≤ 3 := hTc

/-- Swapping the twin leaves `0` and `1`, on values. -/
def mo499982S (n : ℕ) : ℕ := if n = 0 then 1 else if n = 1 then 0 else n

theorem mo499982S_lt {N : ℕ} (hN : 3 ≤ N) (a : Fin N) : mo499982S a.val < N := by
  unfold mo499982S; split_ifs <;> omega

/-- The swap of `0` and `1` as a graph homomorphism (it is an involution). -/
def mo499982H {N : ℕ} (hN : 3 ≤ N) : mo499982G N →g mo499982G N where
  toFun a := ⟨mo499982S a.val, mo499982S_lt hN a⟩
  map_rel' := by
    intro a b h
    rw [mo499982G_adj] at h ⊢
    simp only [mo499982S]
    split_ifs <;> omega

theorem mo499982H_invol {N : ℕ} (hN : 3 ≤ N) (a : Fin N) :
    mo499982H hN (mo499982H hN a) = a := by
  apply Fin.ext
  show mo499982S (mo499982S a.val) = a.val
  rcases Nat.lt_or_ge a.val 2 with h | h
  · interval_cases (a.val) <;> rfl
  · have h0 : a.val ≠ 0 := by omega
    have h1 : a.val ≠ 1 := by omega
    simp [mo499982S, h0, h1]

theorem mo499982_twin {N : ℕ} (hN : 3 ≤ N) (v : Fin N) (hv : 2 ≤ v.val) :
    (mo499982G N).dist ⟨1, by omega⟩ v = (mo499982G N).dist ⟨0, by omega⟩ v := by
  have hG := mo499982G_connected hN
  have h0 : mo499982H hN ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext rfl
  have hvv : mo499982H hN v = v := by
    apply Fin.ext
    show mo499982S v.val = v.val
    unfold mo499982S; split_ifs <;> omega
  have h1 := mo499982_dist_hom hG (mo499982H hN) ⟨0, by omega⟩ v
  have h2 := mo499982_dist_hom hG (mo499982H hN) ⟨1, by omega⟩ v
  rw [h0, hvv] at h1
  have h1' : mo499982H hN ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext rfl
  rw [h1', hvv] at h2
  omega

theorem mo499982_lower {N : ℕ} (hN : 3 ≤ N) : capturedKiller (mo499982G N) = N - 1 := by
  apply le_antisymm (mo499982_upper _ (mo499982G_connected hN))
  apply le_csInf ⟨N - 1, ?_⟩
  · intro k hk
    by_contra hlt
    push Not at hlt
    set W : Finset (Fin N) := (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ with hW
    have hWc : W.card = N - 2 := by
      rw [hW, Finset.card_erase_of_mem (by simp [Fin.ext_iff]), Finset.card_erase_of_mem (by simp),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hs := hk W (by omega) ⟨0, by omega⟩
    have hmem : (⟨1, by omega⟩ : Fin N) ∈ suspects (mo499982G N) ⟨0, by omega⟩ W := by
      intro v hv
      simp only [hW, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff] at hv
      exact mo499982_twin hN v (by omega)
    rw [hs] at hmem
    simp [Fin.ext_iff] at hmem
  · exact mo499982_mem _ (mo499982G_connected hN)

theorem mo499982_main : ∀ N K : ℕ, 3 ≤ N → 3 ≤ K →
    IsGreatest {c : ℕ | ∃ G : SimpleGraph (Fin N), G.Connected ∧
      (∀ v, (G.neighborSet v).ncard ≤ K) ∧ capturedKiller G = c} (N - 1) := by
  intro N K hN hK
  refine ⟨⟨mo499982G N, mo499982G_connected hN, fun v => (mo499982G_degree v).trans hK,
    mo499982_lower hN⟩, ?_⟩
  rintro c ⟨G, hG, _, rfl⟩
  exact mo499982_upper G hG

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_499982.main := OMA.Helpers.mo499982_main
