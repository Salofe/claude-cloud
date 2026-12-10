import OMAStatements.S_mo_124552

/-!
Proof for MO 124552 (Frobenius norms of truncated SVD sums). For any set `S` of indices,
`frobSq (svdSum S) = Sum_{s in S} (σ s)^2`: expanding the square of an entry gives
`Sum_{s, t in S} σ s σ t (Sum_i u s i u t i) (Sum_j v s j v t j)`, and orthonormality kills the
terms with `s ≠ t`. The residual `A - A_k` is the sum over the complementary indices `k ≤ s`.
-/

namespace OMA.Helpers

open OMA.S_mo_124552 Finset

theorem mo124552_entry {m n r : ℕ} (S : Finset (Fin r)) (σ : Fin r → ℝ)
    (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    svdSum S σ u v i j = ∑ s ∈ S, σ s * (u s i * v s j) := by
  simp [svdSum, Matrix.sum_apply, Matrix.vecMulVec_apply]

theorem mo124552_frob {m n r : ℕ} (S : Finset (Fin r)) (σ : Fin r → ℝ)
    (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ)
    (hu : ∀ a b : Fin r, dotProduct (u a) (u b) = if a = b then 1 else 0)
    (hv : ∀ a b : Fin r, dotProduct (v a) (v b) = if a = b then 1 else 0) :
    frobSq (svdSum S σ u v) = ∑ s ∈ S, (σ s) ^ 2 := by
  unfold frobSq
  simp_rw [mo124552_entry, sq, Finset.sum_mul_sum]
  calc ∑ i : Fin m, ∑ j : Fin n, ∑ s ∈ S, ∑ t ∈ S, σ s * (u s i * v s j) * (σ t * (u t i * v t j))
      = ∑ i : Fin m, ∑ s ∈ S, ∑ j : Fin n, ∑ t ∈ S,
          σ s * (u s i * v s j) * (σ t * (u t i * v t j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin m, ∑ s ∈ S, ∑ t ∈ S, ∑ j : Fin n,
          σ s * (u s i * v s j) * (σ t * (u t i * v t j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s ∈ S, ∑ i : Fin m, ∑ t ∈ S, ∑ j : Fin n,
          σ s * (u s i * v s j) * (σ t * (u t i * v t j)) := Finset.sum_comm
    _ = ∑ s ∈ S, ∑ t ∈ S, ∑ i : Fin m, ∑ j : Fin n,
          σ s * (u s i * v s j) * (σ t * (u t i * v t j)) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s ∈ S, ∑ t ∈ S, σ s * σ t * (dotProduct (u s) (u t) * dotProduct (v s) (v t)) := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        rw [dotProduct, dotProduct, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ s ∈ S, σ s * σ s := by
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.sum_eq_single s]
        · simp [hu, hv]
        · intro t _ hts
          simp [hu, hv, Ne.symm hts]
        · intro h
          exact absurd hs h

theorem mo124552_main {m n r : ℕ} (σ : Fin r → ℝ)
    (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ)
    (hu : ∀ a b : Fin r, dotProduct (u a) (u b) = if a = b then 1 else 0)
    (hv : ∀ a b : Fin r, dotProduct (v a) (v b) = if a = b then 1 else 0)
    (k : ℕ) :
    let A := svdSum Finset.univ σ u v
    let A_k := svdSum (Finset.univ.filter (fun s : Fin r => s.val < k)) σ u v
    frobSq A = ∑ s : Fin r, (σ s) ^ 2 ∧
    frobSq (A - A_k) = ∑ s ∈ Finset.univ.filter (fun s : Fin r => k ≤ s.val), (σ s) ^ 2 ∧
    frobSq A = frobSq A_k + frobSq (A - A_k) := by
  intro A A_k
  have hres : A - A_k = svdSum (Finset.univ.filter (fun s : Fin r => k ≤ s.val)) σ u v := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin r => s.val < k)
      (fun s => σ s • Matrix.vecMulVec (u s) (v s))
    simp only [A, A_k, svdSum, ← h, not_lt, add_sub_cancel_left]
  have h1 := mo124552_frob Finset.univ σ u v hu hv
  have h2 := mo124552_frob (Finset.univ.filter (fun s : Fin r => s.val < k)) σ u v hu hv
  have h3 := mo124552_frob (Finset.univ.filter (fun s : Fin r => k ≤ s.val)) σ u v hu hv
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin r => s.val < k)
    (fun s => (σ s) ^ 2)
  simp only [not_lt] at hsplit
  refine ⟨h1, ?_, ?_⟩
  · rw [hres, h3]
  · rw [hres, h1, h2, h3, hsplit]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_124552.main := by
  intro m n r σ u v hu hv k
  exact OMA.Helpers.mo124552_main σ u v hu hv k
