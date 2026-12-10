import OMAStatements.S_mo_218258
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_218258 SimpleGraph

/-- Edge table of the 3-cube on `Fin 8` (vertices are 3-bit words). -/
def m218cubeB (a b : Fin 8) : Bool :=
  (a.val, b.val) ∈ [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5),
    (4, 6), (5, 7), (6, 7), (1, 0), (2, 0), (4, 0), (3, 1), (5, 1), (3, 2), (6, 2), (7, 3),
    (5, 4), (6, 4), (7, 5), (7, 6)]

/-- Edge table of the Wagner graph (8-cycle with the four long diagonals). -/
def m218wagB (a b : Fin 8) : Bool :=
  (a.val, b.val) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0), (0, 4),
    (1, 5), (2, 6), (3, 7), (1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (7, 6), (0, 7),
    (4, 0), (5, 1), (6, 2), (7, 3)]

/-- The graph with a symmetric irreflexive Boolean edge table. -/
def m218graph (t : Fin 8 → Fin 8 → Bool) (hs : ∀ a b, t a b = t b a) (hl : ∀ a, t a a = false) :
    SimpleGraph (Fin 8) where
  Adj a b := t a b = true
  symm := ⟨fun a b h => by rw [hs]; exact h⟩
  loopless := ⟨fun a h => by rw [hl] at h; exact Bool.false_ne_true h⟩

instance m218dec (t : Fin 8 → Fin 8 → Bool) (hs : ∀ a b, t a b = t b a)
    (hl : ∀ a, t a a = false) : DecidableRel (m218graph t hs hl).Adj :=
  fun a b => inferInstanceAs (Decidable (t a b = true))

theorem m218_d1 (G : SimpleGraph (Fin 8)) (w : Fin 8) (h : G.Adj 0 w) : G.edist 0 w = 1 :=
  edist_eq_one_iff_adj.mpr h

theorem m218_eq2_common (G : SimpleGraph (Fin 8)) (w : Fin 8) (h : G.edist 0 w = 2) :
    ∃ u, G.Adj 0 u ∧ G.Adj u w := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe h
  cases p with
  | nil => simp at hp
  | cons h1 p =>
    cases p with
    | nil => simp at hp
    | cons h2 p =>
      cases p with
      | nil => exact ⟨_, h1, h2⟩
      | cons h3 p => simp at hp

theorem m218_exact (G : SimpleGraph (Fin 8)) (w : Fin 8) (n : ℕ) (hle : G.edist 0 w ≤ n)
    (hne : ∀ m : ℕ, m < n → G.edist 0 w ≠ m) : G.edist 0 w = n := by
  have htop : G.edist 0 w ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hk] at hle hne ⊢
  have : k ≤ n := by exact_mod_cast hle
  by_cases hkn : k < n
  · exact absurd rfl (hne k hkn)
  · congr 1; omega

theorem m218_d2 (G : SimpleGraph (Fin 8)) (w u : Fin 8) (hw : w ≠ 0) (hn : ¬ G.Adj 0 w)
    (h1 : G.Adj 0 u) (h2 : G.Adj u w) : G.edist 0 w = 2 := by
  refine m218_exact G w 2 ?_ ?_
  · exact (edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))).trans (by simp)
  · intro m hm
    interval_cases m
    · exact fun h => hw (edist_eq_zero_iff.mp h).symm
    · exact fun h => hn (edist_eq_one_iff_adj.mp h)

theorem m218_layer (G : SimpleGraph (Fin 8)) (d : Fin 8 → ℕ) (hd : ∀ w, G.edist 0 w = d w)
    (k : ℕ) : layerSize G 0 k = (Finset.univ.filter (fun w => d w = k)).card := by
  unfold layerSize
  have : {w | G.edist 0 w = k} = ((Finset.univ.filter (fun w => d w = k) : Finset (Fin 8)) :
      Set (Fin 8)) := by
    ext w
    simp [hd w]
  rw [this, Set.ncard_coe_finset]

theorem m218_deg (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] (v : Fin 8) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]

theorem m218_conn (G : SimpleGraph (Fin 8)) (d : Fin 8 → ℕ) (hd : ∀ w, G.edist 0 w = d w) :
    G.Connected := by
  rw [connected_iff_exists_forall_reachable]
  exact ⟨0, fun w => reachable_of_edist_ne_top (by rw [hd w]; exact ENat.natCast_ne_top _)⟩

end OMA.Helpers

open OMA.Helpers SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_mo_218258.main := by
  let G := m218graph m218cubeB (by decide) (by decide)
  let H := m218graph m218wagB (by decide) (by decide)
  have adjG : ∀ a b, G.Adj a b ↔ m218cubeB a b = true := fun _ _ => Iff.rfl
  have adjH : ∀ a b, H.Adj a b ↔ m218wagB a b = true := fun _ _ => Iff.rfl
  let dG : Fin 8 → ℕ := ![0, 1, 1, 2, 1, 2, 2, 3]
  let dH : Fin 8 → ℕ := ![0, 1, 2, 2, 1, 2, 2, 1]
  have hdG : ∀ w, G.edist 0 w = dG w := by
    intro w
    fin_cases w
    · exact edist_eq_zero_iff.mpr rfl
    · exact m218_d1 G _ ((adjG _ _).mpr (by decide))
    · exact m218_d1 G _ ((adjG _ _).mpr (by decide))
    · exact m218_d2 G _ 1 (by decide) (by rw [adjG]; decide) ((adjG _ _).mpr (by decide))
        ((adjG _ _).mpr (by decide))
    · exact m218_d1 G _ ((adjG _ _).mpr (by decide))
    · exact m218_d2 G _ 1 (by decide) (by rw [adjG]; decide) ((adjG _ _).mpr (by decide))
        ((adjG _ _).mpr (by decide))
    · exact m218_d2 G _ 2 (by decide) (by rw [adjG]; decide) ((adjG _ _).mpr (by decide))
        ((adjG _ _).mpr (by decide))
    · refine m218_exact G _ 3 ?_ ?_
      · have h1 : G.Adj 0 1 := (adjG _ _).mpr (by decide)
        have h2 : G.Adj 1 3 := (adjG _ _).mpr (by decide)
        have h3 : G.Adj 3 7 := (adjG _ _).mpr (by decide)
        exact (edist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)))).trans (by simp)
      · intro m hm
        interval_cases m
        · exact fun h => absurd (edist_eq_zero_iff.mp h) (by decide)
        · exact fun h => absurd ((adjG _ _).mp (edist_eq_one_iff_adj.mp h)) (by decide)
        · intro h
          obtain ⟨u, h1, h2⟩ := m218_eq2_common G _ h
          rw [adjG] at h1 h2
          revert u
          decide
  have hdH : ∀ w, H.edist 0 w = dH w := by
    intro w
    fin_cases w
    · exact edist_eq_zero_iff.mpr rfl
    · exact m218_d1 H _ ((adjH _ _).mpr (by decide))
    · exact m218_d2 H _ 1 (by decide) (by rw [adjH]; decide) ((adjH _ _).mpr (by decide))
        ((adjH _ _).mpr (by decide))
    · exact m218_d2 H _ 4 (by decide) (by rw [adjH]; decide) ((adjH _ _).mpr (by decide))
        ((adjH _ _).mpr (by decide))
    · exact m218_d1 H _ ((adjH _ _).mpr (by decide))
    · exact m218_d2 H _ 1 (by decide) (by rw [adjH]; decide) ((adjH _ _).mpr (by decide))
        ((adjH _ _).mpr (by decide))
    · exact m218_d2 H _ 7 (by decide) (by rw [adjH]; decide) ((adjH _ _).mpr (by decide))
        ((adjH _ _).mpr (by decide))
    · exact m218_d1 H _ ((adjH _ _).mpr (by decide))
  refine ⟨G, H, m218_conn G dG hdG, m218_conn H dH hdH, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; rw [m218_deg]; revert v; decide
  · intro v; rw [m218_deg]; revert v; decide
  · rw [m218_layer G dG hdG]; decide
  · rw [m218_layer H dH hdH]; decide
  · intro k
    rw [m218_layer G dG hdG]
    by_cases hk : k ≤ 3
    · interval_cases k <;> decide
    · have : Finset.univ.filter (fun w => dG w = k) = ∅ := by
        ext w; fin_cases w <;> simp [dG] <;> omega
      rw [this]; simp
  · intro k
    rw [m218_layer H dH hdH]
    by_cases hk : k ≤ 2
    · interval_cases k <;> decide
    · have : Finset.univ.filter (fun w => dH w = k) = ∅ := by
        ext w; fin_cases w <;> simp [dH] <;> omega
      rw [this]; simp
