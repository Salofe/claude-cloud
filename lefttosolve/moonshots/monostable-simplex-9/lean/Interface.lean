import Mathlib

/-!
Shared interface for the Lean proof that no monostable simplex exists in dimension nine.
Statement definitions (`centroid`, `StableFacet`) are copied verbatim from statement.lean.
Three independent parts (A geometry, B relabelling, C certificates) are assembled in `not_main`.
-/

namespace OMA.Physics.MonostableSimplexNine

noncomputable def centroid (v : Fin 10 → Fin 9 → ℝ) : Fin 9 → ℝ :=
  fun c => (∑ l, v l c) / 10

def StableFacet (v : Fin 10 → Fin 9 → ℝ) (i : Fin 10) : Prop :=
  ∃ w : Fin 10 → ℝ, w i = 0 ∧ (∀ j, j ≠ i → 0 < w j) ∧ ∑ j, w j = 1 ∧
    ∀ j k, j ≠ i → k ≠ i →
      ∑ c, (centroid v c - ∑ l, w l * v l c) * (v j c - v k c) = 0

/-- Inner product on `Fin 9 → ℝ`, written out. -/
def dot (x y : Fin 9 → ℝ) : ℝ := ∑ c, x c * y c

/-! ### Preorder patterns (shared by parts B and C)

A rooted tree on positions `0..n` listed in depth-first preorder is stored as a list of length `n`, newest
position first: `parentOf p k` is the parent position of position `k` (for `1 ≤ k ≤ n`). -/

/-- Parent position of position `k` (`1 ≤ k ≤ p.length`). -/
def parentOf (p : List ℕ) (k : ℕ) : ℕ := p.getD (p.length - k) 0

/-- Ancestors-or-self of position `k`, with fuel. -/
def ancAux (p : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | fuel + 1, k => if k = 0 then [0] else k :: ancAux p fuel (parentOf p k)

/-- Ancestors-or-self of the last position. A new position may be attached to any of them. -/
def anc (p : List ℕ) : List ℕ := ancAux p p.length p.length

/-- All preorder patterns with `n + 1` positions. -/
def gen : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (gen n).flatMap (fun p => (anc p).map (fun a => a :: p))

theorem gen_nine_length : (gen 9).length = 4862 := by decide +kernel

/-! ### Part A (geometry) -/
theorem exists_gradients (v : Fin 10 → Fin 9 → ℝ) (hv : AffineIndependent ℝ v) :
    ∃ g : Fin 10 → Fin 9 → ℝ, (∀ c, ∑ i, g i c = 0) ∧ (∀ i j, i ≠ j → g i ≠ g j) ∧
      ∀ i, ¬ StableFacet v i → ∃ j, j ≠ i ∧ dot (g i) (g i) ≤ dot (g i) (g j) := by
  sorry

/-! ### Part B (relabelling into a preorder pattern) -/
theorem exists_preorder (f : Fin 10 → Fin 10) (r : Fin 10) (ν : Fin 10 → ℝ)
    (hf : ∀ i, i ≠ r → ν i < ν (f i)) :
    ∃ (e : Fin 10 ≃ Fin 10) (p : List ℕ), p ∈ gen 9 ∧ e 0 = r ∧
      ∀ m : Fin 10, m ≠ 0 → ((e.symm (f (e m)) : Fin 10) : ℕ) = parentOf p m := by
  sorry

/-! ### Part C (certificates) -/
theorem pattern_impossible (p : List ℕ) (hp : p ∈ gen 9) (x : Fin 10 → Fin 9 → ℝ)
    (hsum : ∀ c, ∑ m, x m c = 0) (hne : ∃ m, x m ≠ 0)
    (h : ∀ m : Fin 10, m ≠ 0 →
      ∃ q : Fin 10, (q : ℕ) = parentOf p m ∧ dot (x m) (x m) ≤ dot (x m) (x q)) : False := by
  sorry

/-! ### Assembly -/
theorem dot_lt_of_le {a b : Fin 9 → ℝ} (h : dot a a ≤ dot a b) (hab : a ≠ b) : dot a a < dot b b := by
  have hpos : 0 < dot (a - b) (a - b) := by
    unfold dot
    have hne : ∃ c, a c - b c ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hab (funext fun c => sub_eq_zero.mp (hcon c))
    obtain ⟨c0, hc0⟩ := hne
    calc (0:ℝ) < (a c0 - b c0) * (a c0 - b c0) := mul_self_pos.mpr hc0
      _ ≤ ∑ c, (a - b) c * (a - b) c :=
        Finset.single_le_sum (f := fun c => (a - b) c * (a - b) c)
          (fun c _ => mul_self_nonneg _) (Finset.mem_univ c0)
  have hexp : dot (a - b) (a - b) = dot a a - 2 * dot a b + dot b b := by
    unfold dot
    simp only [Pi.sub_apply]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    · apply Finset.sum_congr rfl
      intro c _
      ring_nf
      sorry
  linarith

theorem no_falling_tree (g : Fin 10 → Fin 9 → ℝ) (hsum : ∀ c, ∑ i, g i c = 0)
    (hinj : ∀ i j, i ≠ j → g i ≠ g j) (r : Fin 10)
    (h : ∀ i, i ≠ r → ∃ j, j ≠ i ∧ dot (g i) (g i) ≤ dot (g i) (g j)) : False := by
  sorry

theorem not_main :
    ¬ ∃ v : Fin 10 → Fin 9 → ℝ, AffineIndependent ℝ v ∧ ∃! i, StableFacet v i := by
  rintro ⟨v, hv, r, -, hr⟩
  obtain ⟨g, hsum, hinj, hg⟩ := exists_gradients v hv
  exact no_falling_tree g hsum hinj r (fun i hi => hg i (fun hs => hi (hr i hs)))

end OMA.Physics.MonostableSimplexNine
