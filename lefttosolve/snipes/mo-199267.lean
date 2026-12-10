import OMAStatements.S_mo_199267
import Mathlib

open Matrix Finset

namespace OMA.Helpers

theorem mo199267_lap_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ)
    (hd : 0 < d) (hreg : G.IsRegularOfDegree d) :
    OMA.S_mo_199267.lap G d = ((d : ℝ)⁻¹) • G.lapMatrix ℝ := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  ext i j
  simp only [OMA.S_mo_199267.lap, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, hreg.degree_eq, smul_eq_mul]
  split_ifs
  · field_simp
  · simp

theorem mo199267_ind_mul_sum {n : ℕ} (S : Finset (Fin n)) (Y : Fin n → ℝ) :
    ∑ i, (if i ∈ S then (1 : ℝ) else 0) * Y i = ∑ i ∈ S, Y i := by
  simp [ite_mul]

theorem mo199267_compl_ind_mul_sum {n : ℕ} (S : Finset (Fin n)) (Y : Fin n → ℝ) :
    ∑ i, (1 - if i ∈ S then (1 : ℝ) else 0) * Y i = ∑ i ∈ Sᶜ, Y i := by
  rw [← mo199267_ind_mul_sum Sᶜ]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ S <;> simp [h]

theorem mo199267_psd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ)
    (hd : 0 < d) (hreg : G.IsRegularOfDegree d) :
    (OMA.S_mo_199267.lap G d).PosSemidef := by
  rw [mo199267_lap_eq G d hd hreg]
  exact (SimpleGraph.posSemidef_lapMatrix ℝ G).smul (by positivity)

theorem mo199267_holder {n : ℕ} (S : Finset (Fin n)) (g : Fin n → ℝ) :
    (∑ i ∈ S, g i) ^ 4 ≤ (S.card : ℝ) ^ 3 * ∑ i, g i ^ 4 := by
  have h1 : (∑ i ∈ S, g i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, g i ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : (∑ i ∈ S, g i ^ 2) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (g i ^ 2) ^ 2 := sq_sum_le_card_mul_sum_sq
  have h3 : ∑ i ∈ S, (g i ^ 2) ^ 2 ≤ ∑ i, g i ^ 4 := by
    calc ∑ i ∈ S, (g i ^ 2) ^ 2 = ∑ i ∈ S, g i ^ 4 := by
          refine Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ ∑ i, g i ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => by positivity)
  have hs : (0 : ℝ) ≤ S.card := by positivity
  have hq : 0 ≤ ∑ i ∈ S, g i ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
  have e : (∑ i ∈ S, g i) ^ 4 = ((∑ i ∈ S, g i) ^ 2) ^ 2 := by ring
  rw [e]
  calc ((∑ i ∈ S, g i) ^ 2) ^ 2 ≤ ((S.card : ℝ) * ∑ i ∈ S, g i ^ 2) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) h1
    _ = (S.card : ℝ) ^ 2 * (∑ i ∈ S, g i ^ 2) ^ 2 := by ring
    _ ≤ (S.card : ℝ) ^ 2 * ((S.card : ℝ) * ∑ i, g i ^ 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact h2.trans (mul_le_mul_of_nonneg_left h3 hs)
    _ = (S.card : ℝ) ^ 3 * ∑ i, g i ^ 4 := by ring

theorem mo199267_cut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ)
    (hd : 0 < d) (hreg : G.IsRegularOfDegree d) (S : Finset (Fin n)) :
    (fun i => if i ∈ S then (1 : ℝ) else 0) ⬝ᵥ (OMA.S_mo_199267.lap G d *ᵥ
      (fun i => if i ∈ S then (1 : ℝ) else 0)) = (OMA.S_mo_199267.cut G S : ℝ) / d := by
  set f : Fin n → ℝ := fun i => if i ∈ S then (1 : ℝ) else 0 with hf
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hff : f ⬝ᵥ f = S.card := by
    simp [f, dotProduct]
  have hcut : (OMA.S_mo_199267.cut G S : ℝ) =
      ∑ i, ∑ j, if G.Adj i j then f i * (1 - f j) else 0 := by
    have e1 : ∀ i, (∑ j, if G.Adj i j then f i * (1 - f j) else 0) =
        f i * ∑ j, (1 - f j) * (if G.Adj i j then (1 : ℝ) else 0) := by
      intro i
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    simp only [e1]
    unfold OMA.S_mo_199267.cut
    rw [card_filter, sum_product]
    push_cast
    simp only [hf, mo199267_ind_mul_sum, mo199267_compl_ind_mul_sum]
  have hdeg : (∑ i, ∑ j, if G.Adj i j then f i else 0) = (d : ℝ) * S.card := by
    calc (∑ i, ∑ j, if G.Adj i j then f i else 0) = ∑ i, f i * (G.degree i : ℝ) := by
          refine sum_congr rfl fun i _ => ?_
          rw [SimpleGraph.degree_eq_sum_if_adj, Finset.mul_sum]
          refine sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
      _ = d * S.card := by simp [f, hreg.degree_eq, mul_comm]
  have hA : f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) = d * S.card - OMA.S_mo_199267.cut G S := by
    rw [SimpleGraph.dotProduct_mulVec_adjMatrix, hcut, ← hdeg, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  simp only [OMA.S_mo_199267.lap, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, hff, hA, smul_eq_mul]
  field_simp
  ring

theorem mo199267_spec {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.PosSemidef) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ),
      (∀ i k, ∑ j, U i j * U k j = if i = k then 1 else 0) ∧
      (∀ j k, ∑ i, U i j * U i k = if j = k then 1 else 0) ∧
      (∀ j, L *ᵥ (fun i => U i j) = μ j • (fun i => U i j)) ∧ (∀ j, 0 ≤ μ j) := by
  refine ⟨(hL.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ), hL.1.eigenvalues, ?_, ?_, ?_,
    fun j => hL.eigenvalues_nonneg j⟩
  · intro i k
    have h := Matrix.mem_unitaryGroup_iff.mp hL.1.eigenvectorUnitary.2
    have := congrFun (congrFun h i) k
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using this
  · intro j k
    have h := Matrix.mem_unitaryGroup_iff'.mp hL.1.eigenvectorUnitary.2
    have := congrFun (congrFun h j) k
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using this
  · intro j
    have e : (fun i => (hL.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i j) =
        ⇑(hL.1.eigenvectorBasis j) := funext (fun i => hL.1.eigenvectorUnitary_apply i j)
    rw [e]
    exact hL.1.mulVec_eigenvectorBasis j

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_199267.main := by
  intro n G _ d hd hreg lam C δ hl0 hl1 hW S hS hSδ
  obtain ⟨U, μ, hrow, hcol, heig, hμ0⟩ :=
    OMA.Helpers.mo199267_spec _ (OMA.Helpers.mo199267_psd G d hd hreg)
  obtain ⟨f, hf⟩ : ∃ f : Fin n → ℝ, f = fun i => if i ∈ S then (1 : ℝ) else 0 := ⟨_, rfl⟩
  have hfi : ∀ i, f i = if i ∈ S then (1 : ℝ) else 0 := by intro i; rw [hf]
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ, ∀ j, c j = ∑ i, U i j * f i := ⟨_, fun j => rfl⟩
  have heig' : ∀ i j, ∑ k, OMA.S_mo_199267.lap G d i k * U k j = μ j * U i j := by
    intro i j
    have := congrFun (heig j) i
    simpa [Matrix.mulVec, dotProduct] using this
  have hrecon : ∀ k, ∑ j, c j * U k j = f k := by
    intro k
    calc ∑ j, c j * U k j = ∑ j, ∑ i, f i * (U i j * U k j) := by
          refine sum_congr rfl fun j _ => ?_
          rw [hc j, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ i, f i * (if i = k then 1 else 0) := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, hrow]
      _ = f k := by simp
  have hpars : ∑ j, c j ^ 2 = S.card := by
    calc ∑ j, c j ^ 2 = ∑ j, ∑ i, f i * (c j * U i j) := by
          refine sum_congr rfl fun j _ => ?_
          rw [sq]
          nth_rewrite 2 [hc j]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ i, f i * f i := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, hrecon]
      _ = S.card := by simp [hfi]
  have hLf : ∀ i, (OMA.S_mo_199267.lap G d *ᵥ f) i = ∑ j, c j * μ j * U i j := by
    intro i
    simp only [dotProduct, Matrix.mulVec]
    calc ∑ k, OMA.S_mo_199267.lap G d i k * f k
        = ∑ k, ∑ j, c j * (OMA.S_mo_199267.lap G d i k * U k j) := by
          refine sum_congr rfl fun k _ => ?_
          rw [← hrecon k, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = ∑ j, c j * μ j * U i j := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, heig']
          ring
  have hQ : f ⬝ᵥ (OMA.S_mo_199267.lap G d *ᵥ f) = ∑ j, μ j * c j ^ 2 := by
    simp only [dotProduct, hLf]
    calc ∑ i, f i * ∑ j, c j * μ j * U i j = ∑ i, ∑ j, c j * μ j * (U i j * f i) := by
          refine sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = ∑ j, μ j * c j ^ 2 := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, ← hc j]
          ring
  have hcutQ : f ⬝ᵥ (OMA.S_mo_199267.lap G d *ᵥ f) = (OMA.S_mo_199267.cut G S : ℝ) / d := by
    rw [hf]
    exact OMA.Helpers.mo199267_cut G d hd hreg S
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n), T = Finset.univ.filter (fun j => μ j < lam) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin n → ℝ, g = ∑ j ∈ T, c j • (fun i => U i j) := ⟨_, rfl⟩
  have hgi : ∀ i, g i = ∑ j ∈ T, c j * U i j := by
    intro i
    rw [hg]
    simp [Finset.sum_apply]
  have hgW : g ∈ OMA.S_mo_199267.W G d lam := by
    rw [hg]
    refine Submodule.sum_mem _ (fun j hj => Submodule.smul_mem _ _ ?_)
    have hjl : μ j < lam := by
      rw [hT] at hj
      simpa using hj
    have hmem : (fun i => U i j) ∈
        Module.End.eigenspace (Matrix.toLin' (OMA.S_mo_199267.lap G d)) (μ j) := by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      exact heig j
    unfold OMA.S_mo_199267.W
    exact (le_iSup₂ (f := fun (m : ℝ) (_ : m < lam) =>
      Module.End.eigenspace (Matrix.toLin' (OMA.S_mo_199267.lap G d)) m) (μ j) hjl) hmem
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ j ∈ T, c j ^ 2 := ⟨_, rfl⟩
  have hfg : ∑ i ∈ S, g i = A := by
    rw [← OMA.Helpers.mo199267_ind_mul_sum S g]
    simp only [← hfi]
    calc ∑ i, f i * g i = ∑ i, ∑ j ∈ T, c j * (U i j * f i) := by
          refine sum_congr rfl fun i _ => ?_
          rw [hgi, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = A := by
          rw [Finset.sum_comm, hA]
          refine sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, ← hc j]
          ring
  have hgU : ∀ j ∈ T, ∑ i, g i * U i j = c j := by
    intro j hj
    calc ∑ i, g i * U i j = ∑ i, ∑ k ∈ T, c k * (U i k * U i j) := by
          refine sum_congr rfl fun i _ => ?_
          rw [hgi, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k _ => by ring)
      _ = ∑ k ∈ T, c k * (if k = j then 1 else 0) := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum, hcol]
      _ = c j := by simp [hj]
  have hgg : ∑ i, g i ^ 2 = A := by
    calc ∑ i, g i ^ 2 = ∑ i, ∑ j ∈ T, c j * (g i * U i j) := by
          refine sum_congr rfl fun i _ => ?_
          rw [sq]
          nth_rewrite 2 [hgi i]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = A := by
          rw [Finset.sum_comm, hA]
          refine sum_congr rfl fun j hj => ?_
          rw [← Finset.mul_sum, hgU j hj]
          ring
  -- spectral lower bound
  have hlow : lam * (S.card - A) ≤ (OMA.S_mo_199267.cut G S : ℝ) / d := by
    rw [← hcutQ, hQ, ← hpars]
    have hA' : A = ∑ j, if μ j < lam then c j ^ 2 else 0 := by
      rw [hA, hT, Finset.sum_filter]
    rw [hA']
    have key : ∀ j, lam * c j ^ 2 - lam * (if μ j < lam then c j ^ 2 else 0) ≤ μ j * c j ^ 2 := by
      intro j
      split_ifs with h
      · nlinarith [hμ0 j, sq_nonneg (c j)]
      · have h' := not_lt.mp h
        nlinarith [sq_nonneg (c j)]
    calc lam * (∑ j, c j ^ 2 - ∑ j, (if μ j < lam then c j ^ 2 else 0))
        = ∑ j, (lam * c j ^ 2 - lam * (if μ j < lam then c j ^ 2 else 0)) := by
          rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
      _ ≤ ∑ j, μ j * c j ^ 2 := Finset.sum_le_sum (fun j _ => key j)
  -- sizes
  have hn : 0 < n := by
    obtain ⟨i, _⟩ := hS
    exact Fin.pos i
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hs1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have hs0 : (0 : ℝ) ≤ S.card := by positivity
  have hsle : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hδpos : 0 < δ := by
    by_contra h
    have : δ * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hN.le
    linarith
  -- fourth-moment bound
  have hW' := hW g hgW
  rw [hgg] at hW'
  have hR : ∑ i, g i ^ 4 ≤ C * A ^ 2 / n := by
    have h1 : (∑ i, g i ^ 4) / n * n ≤ C * (A / n) ^ 2 * n :=
      mul_le_mul_of_nonneg_right hW' hN.le
    have e1 : (∑ i, g i ^ 4) / n * n = ∑ i, g i ^ 4 := by field_simp
    have e2 : C * (A / n) ^ 2 * n = C * A ^ 2 / n := by field_simp
    rw [e1, e2] at h1
    exact h1
  have hRN : (∑ i, g i ^ 4) * n ≤ C * A ^ 2 := (le_div_iff₀ hN).mp hR
  have hhold := OMA.Helpers.mo199267_holder S g
  rw [hfg] at hhold
  have h4 : A ^ 4 * n ≤ (S.card : ℝ) ^ 3 * (C * A ^ 2) := by
    calc A ^ 4 * n ≤ (S.card : ℝ) ^ 3 * (∑ i, g i ^ 4) * n :=
          mul_le_mul_of_nonneg_right hhold hN.le
      _ = (S.card : ℝ) ^ 3 * ((∑ i, g i ^ 4) * n) := by ring
      _ ≤ (S.card : ℝ) ^ 3 * (C * A ^ 2) := mul_le_mul_of_nonneg_left hRN (by positivity)
  have hAle : A ≤ S.card * √(C * δ) := by
    rcases eq_or_lt_of_le hA0 with h0 | hpos
    · rw [← h0]
      exact mul_nonneg hs0 (Real.sqrt_nonneg _)
    · have hA2 : 0 < A ^ 2 := by positivity
      have h5 : A ^ 2 * n ≤ (S.card : ℝ) ^ 3 * C := by
        have : A ^ 2 * (A ^ 2 * n) ≤ A ^ 2 * ((S.card : ℝ) ^ 3 * C) := by
          calc A ^ 2 * (A ^ 2 * n) = A ^ 4 * n := by ring
            _ ≤ (S.card : ℝ) ^ 3 * (C * A ^ 2) := h4
            _ = A ^ 2 * ((S.card : ℝ) ^ 3 * C) := by ring
        exact le_of_mul_le_mul_left this hA2
      have hC : 0 ≤ C := by
        by_contra hC
        have : (S.card : ℝ) ^ 3 * C < 0 := mul_neg_of_pos_of_neg (by positivity) (lt_of_not_ge hC)
        have : 0 < A ^ 2 * n := mul_pos hA2 hN
        linarith
      have h6 : A ^ 2 * n ≤ (S.card : ℝ) ^ 2 * (C * δ) * n := by
        calc A ^ 2 * n ≤ (S.card : ℝ) ^ 3 * C := h5
          _ = (S.card : ℝ) ^ 2 * C * S.card := by ring
          _ ≤ (S.card : ℝ) ^ 2 * C * (δ * n) := mul_le_mul_of_nonneg_left hSδ (by positivity)
          _ = (S.card : ℝ) ^ 2 * (C * δ) * n := by ring
      have h7 : A ^ 2 ≤ (S.card : ℝ) ^ 2 * (C * δ) := le_of_mul_le_mul_right h6 hN
      have hr : (√(C * δ)) ^ 2 = C * δ := Real.sq_sqrt (by positivity)
      have h8 : A ^ 2 ≤ ((S.card : ℝ) * √(C * δ)) ^ 2 := by
        rw [mul_pow, hr]
        exact h7
      have h9 := Real.sqrt_le_sqrt h8
      rwa [Real.sqrt_sq hA0, Real.sqrt_sq (by positivity)] at h9
  -- conclusion
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hX : lam * (S.card - S.card * √(C * δ)) ≤ (OMA.S_mo_199267.cut G S : ℝ) / d :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith [hAle]) hl0) hlow
  have hcut0 : (0 : ℝ) ≤ OMA.S_mo_199267.cut G S := Nat.cast_nonneg _
  have hcutle : (OMA.S_mo_199267.cut G S : ℝ) ≤ S.card * ((n : ℝ) - S.card) := by
    have h1 : OMA.S_mo_199267.cut G S ≤ S.card * (n - S.card) := by
      unfold OMA.S_mo_199267.cut
      calc _ ≤ (S ×ˢ Sᶜ).card := Finset.card_filter_le _ _
        _ = S.card * (n - S.card) := by
          rw [Finset.card_product, Finset.card_compl, Fintype.card_fin]
    calc (OMA.S_mo_199267.cut G S : ℝ) ≤ ((S.card * (n - S.card) : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ = S.card * ((n : ℝ) - S.card) := by
          push_cast [Nat.cast_sub hsle]
          ring
  unfold OMA.S_mo_199267.φ
  by_cases hXle : lam * (1 - √(C * δ)) ≤ 0
  · refine le_trans hXle (div_nonneg hcut0 (mul_nonneg hd0.le (le_min hs0 ?_)))
    have : (S.card : ℝ) ≤ n := by exact_mod_cast hsle
    linarith
  · have hXpos : 0 < lam * (1 - √(C * δ)) := lt_of_not_ge hXle
    have hsX : S.card * (lam * (1 - √(C * δ))) * d ≤ OMA.S_mo_199267.cut G S := by
      have := (le_div_iff₀ hd0).mp hX
      have e : lam * (S.card - S.card * √(C * δ)) * d = S.card * (lam * (1 - √(C * δ))) * d := by
        ring
      rw [e] at this
      exact this
    have hcutpos : (0 : ℝ) < OMA.S_mo_199267.cut G S :=
      lt_of_lt_of_le (by positivity) hsX
    have hns : 0 < (n : ℝ) - S.card := by
      by_contra h
      have h' := le_of_not_gt h
      have : (S.card : ℝ) * ((n : ℝ) - S.card) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 h'
      linarith
    have hm : 0 < min (S.card : ℝ) ((n : ℝ) - S.card) := lt_min (by positivity) hns
    rw [le_div_iff₀ (mul_pos hd0 hm)]
    have h1 : lam * (1 - √(C * δ)) * (d * min (S.card : ℝ) ((n : ℝ) - S.card)) ≤
        lam * (1 - √(C * δ)) * (d * S.card) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hd0.le) hXpos.le
    have e : lam * (1 - √(C * δ)) * (d * S.card) = S.card * (lam * (1 - √(C * δ))) * d := by ring
    linarith
