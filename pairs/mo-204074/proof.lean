import OMAStatements.S_mo_204074
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_204074 Matrix

/-- Successive coordinate minimisation of a set of real vectors. -/
noncomputable def m204Step (m : ℕ) (K : Set (Fin m → ℝ)) : ℕ → Set (Fin m → ℝ)
  | 0 => K
  | k + 1 =>
    if h : k < m then
      m204Step m K k ∩ {x | x ⟨k, h⟩ = sInf ((fun y => y ⟨k, h⟩) '' m204Step m K k)}
    else m204Step m K k

theorem m204Step_cpt (m : ℕ) (K : Set (Fin m → ℝ)) (hK : IsCompact K) (hne : K.Nonempty) :
    ∀ k, IsCompact (m204Step m K k) ∧ (m204Step m K k).Nonempty := by
  intro k
  induction k with
  | zero => exact ⟨hK, hne⟩
  | succ k ih =>
    by_cases h : k < m
    · simp only [m204Step, h, dif_pos]
      have hc : Continuous fun y : Fin m → ℝ => y ⟨k, h⟩ := continuous_apply _
      refine ⟨ih.1.inter_right (isClosed_eq hc continuous_const), ?_⟩
      have hmem := (ih.1.image hc).sInf_mem (ih.2.image _)
      obtain ⟨x, hx, hxe⟩ := hmem
      exact ⟨x, hx, hxe⟩
    · simp only [m204Step, h, dif_neg, not_false_eq_true]
      exact ih

theorem m204Step_sub (m : ℕ) (K : Set (Fin m → ℝ)) : ∀ k, m204Step m K k ⊆ K := by
  intro k
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    by_cases h : k < m
    · simp only [m204Step, h, dif_pos]
      exact Set.inter_subset_left.trans ih
    · simp only [m204Step, h, dif_neg, not_false_eq_true]
      exact ih

theorem m204Step_mono (m : ℕ) (K : Set (Fin m → ℝ)) :
    ∀ k l, k ≤ l → m204Step m K l ⊆ m204Step m K k := by
  intro k l hkl
  induction l with
  | zero =>
    have : k = 0 := by omega
    subst this; exact le_rfl
  | succ l ih =>
    rcases Nat.lt_or_ge k (l + 1) with hk | hk
    · have hsub : m204Step m K (l + 1) ⊆ m204Step m K l := by
        by_cases h : l < m
        · simp only [m204Step, h, dif_pos]; exact Set.inter_subset_left
        · simp only [m204Step, h, dif_neg, not_false_eq_true]; exact le_rfl
      exact hsub.trans (ih (by omega))
    · have : k = l + 1 := by omega
      subst this; exact le_rfl

theorem m204_lexmin (m : ℕ) (K : Set (Fin m → ℝ)) (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ x ∈ K, ∀ y ∈ K, ¬ toLex y < toLex x := by
  obtain ⟨x, hx⟩ := (m204Step_cpt m K hK hne m).2
  refine ⟨x, m204Step_sub m K m hx, ?_⟩
  intro y hy hlt
  obtain ⟨i, hj, hi⟩ := hlt
  have hxk : ∀ k (h : k < m), x ⟨k, h⟩ =
      sInf ((fun y => y ⟨k, h⟩) '' m204Step m K k) := by
    intro k h
    have := m204Step_mono m K (k + 1) m (by omega) hx
    simp only [m204Step, h, dif_pos] at this
    exact this.2
  have hyk : ∀ k, k ≤ i.val → y ∈ m204Step m K k := by
    intro k
    induction k with
    | zero => intro _; exact hy
    | succ k ih =>
      intro hk
      have h : k < m := by omega
      simp only [m204Step, h, dif_pos]
      refine ⟨ih (by omega), ?_⟩
      show y ⟨k, h⟩ = _
      rw [← hxk k h]
      exact hj ⟨k, h⟩ (show k < i.val by omega)
  have hbdd := ((m204Step_cpt m K hK hne i.val).1.image
    (continuous_apply i : Continuous fun y : Fin m → ℝ => y i)).bddBelow
  have hle : x i ≤ y i := by
    have := hxk i.val i.isLt
    simp only [Fin.eta] at this
    rw [this]
    exact csInf_le hbdd ⟨y, hyk i.val le_rfl, rfl⟩
  exact absurd hi (not_lt.mpr hle)

theorem m204_trans_eq (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Q.transpose * Q = 1 := by
  have := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  simpa [Matrix.star_eq_conjTranspose] using this

theorem m204_eq_trans (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Q * Q.transpose = 1 := by
  have := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ
  simpa [Matrix.star_eq_conjTranspose] using this

theorem m204_mem_og (Q : Matrix (Fin d) (Fin d) ℝ) (h : Q * Q.transpose = 1) :
    Q ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  simpa [Matrix.star_eq_conjTranspose] using h

theorem m204_refl {n d : ℕ} (proper : Bool) (A : Config n d) : Equivalent proper A A :=
  ⟨1, 1, ⟨Submonoid.one_mem _, fun _ => Matrix.det_one⟩, fun i => by simp⟩

theorem m204_symm {n d : ℕ} (proper : Bool) {A B : Config n d} (h : Equivalent proper A B) :
    Equivalent proper B A := by
  obtain ⟨Q, p, ⟨hQ, hdet⟩, hB⟩ := h
  refine ⟨Q.transpose, p⁻¹, ⟨m204_mem_og _ ?_, fun hp => by rw [Matrix.det_transpose]; exact hdet hp⟩, ?_⟩
  · rw [Matrix.transpose_transpose]; exact m204_trans_eq Q hQ
  · intro i
    rw [hB]
    simp [Matrix.mulVec_mulVec, m204_trans_eq Q hQ]

theorem m204_trans {n d : ℕ} (proper : Bool) {A B C : Config n d} (h1 : Equivalent proper A B)
    (h2 : Equivalent proper B C) : Equivalent proper A C := by
  obtain ⟨Q, p, ⟨hQ, hdet⟩, hB⟩ := h1
  obtain ⟨Q', p', ⟨hQ', hdet'⟩, hC⟩ := h2
  refine ⟨Q' * Q, p * p', ⟨Submonoid.mul_mem _ hQ' hQ, fun hp => by
    rw [Matrix.det_mul, hdet hp, hdet' hp, mul_one]⟩, ?_⟩
  intro i
  rw [hC, hB, Matrix.mulVec_mulVec, Equiv.Perm.mul_apply]

theorem m204_adm_cpt (d : ℕ) (proper : Bool) :
    IsCompact {Q : Matrix (Fin d) (Fin d) ℝ | Admissible proper Q} := by
  have hset : {Q : Matrix (Fin d) (Fin d) ℝ | Admissible proper Q} =
      {Q : Matrix (Fin d) (Fin d) ℝ | Q * Q.transpose = 1} ∩
        {Q | proper = true → Q.det = 1} := by
    ext Q
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Admissible]
    exact ⟨fun h => ⟨m204_eq_trans Q h.1, h.2⟩, fun h => ⟨m204_mem_og Q h.1, h.2⟩⟩
  rw [hset]
  have hcl1 : IsClosed {Q : Matrix (Fin d) (Fin d) ℝ | Q * Q.transpose = 1} :=
    isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
  have hcl2 : IsClosed {Q : Matrix (Fin d) (Fin d) ℝ | proper = true → Q.det = 1} := by
    cases proper
    · simp
    · simpa using isClosed_eq (continuous_id.matrix_det) continuous_const
  have hbox : IsCompact {Q : Matrix (Fin d) (Fin d) ℝ | ∀ i j, Q i j ∈ Set.Icc (-1 : ℝ) 1} := by
    have h := isCompact_univ_pi fun _ : Fin d => isCompact_univ_pi fun _ : Fin d =>
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    have e : (Set.univ.pi fun _ : Fin d => Set.univ.pi fun _ : Fin d => Set.Icc (-1 : ℝ) 1) =
        {Q : Fin d → Fin d → ℝ | ∀ i j, Q i j ∈ Set.Icc (-1 : ℝ) 1} := by
      ext Q; simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_setOf_eq]
    rw [e] at h
    exact h
  refine IsCompact.of_isClosed_subset hbox (hcl1.inter hcl2) ?_
  rintro Q ⟨hQ, -⟩ i j
  rw [Set.mem_Icc]
  have hii := congrFun (congrFun hQ i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hii
  have hsq : Q i j ^ 2 ≤ 1 := by
    rw [← hii]
    have := Finset.single_le_sum (f := fun k => Q i k * Q i k) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ j)
    nlinarith
  constructor <;> nlinarith [sq_nonneg (Q i j - 1), sq_nonneg (Q i j + 1)]

theorem m204_orbit_cpt {n d : ℕ} (proper : Bool) (A : Config n d) :
    IsCompact {B | Equivalent proper A B} := by
  have : {B | Equivalent proper A B} = ⋃ p : Equiv.Perm (Fin n),
      (fun Q : Matrix (Fin d) (Fin d) ℝ => fun i => Q *ᵥ A (p i)) ''
        {Q | Admissible proper Q} := by
    ext B
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_image, Equivalent]
    constructor
    · rintro ⟨Q, p, hQ, hB⟩; exact ⟨p, Q, hQ, funext fun i => (hB i).symm⟩
    · rintro ⟨p, Q, hQ, rfl⟩; exact ⟨Q, p, hQ, fun i => rfl⟩
  rw [this]
  exact isCompact_iUnion fun p => (m204_adm_cpt d proper).image
    (continuous_pi fun i => continuous_id.matrix_mulVec continuous_const)

theorem m204_coord_inj {n d : ℕ} {A B : Config n d} (h : coordinates A = coordinates B) :
    A = B := by
  funext i j
  have := congrFun h (finProdFinEquiv (i, j))
  simpa [coordinates] using this

theorem m204_exists_min {n d : ℕ} (proper : Bool) (A : Config n d) :
    ∃ B, Equivalent proper A B ∧ ∀ C, Equivalent proper A C → ¬ Earlier C B := by
  have hcpt : IsCompact (coordinates '' {B | Equivalent proper A B}) :=
    (m204_orbit_cpt proper A).image (continuous_pi fun _ => (continuous_apply _).comp
      (continuous_apply _))
  obtain ⟨x, ⟨B, hB, rfl⟩, hmin⟩ := m204_lexmin _ _ hcpt ⟨_, A, m204_refl proper A, rfl⟩
  exact ⟨B, hB, fun C hC => hmin _ ⟨C, hC, rfl⟩⟩

end OMA.Helpers

open OMA.Helpers OMA.S_mo_204074 in
theorem OMA.solution : type_of% @OMA.S_mo_204074.main := by
  intro n d proper
  choose N hN hmin using fun A : Config n d => m204_exists_min proper A
  have key : ∀ A B, N A = N B ↔ Equivalent proper A B := by
    intro A B
    constructor
    · intro h
      exact m204_trans proper (hN A) (h ▸ m204_symm proper (hN B))
    · intro h
      have h1 := hmin A (N B) (m204_trans proper h (hN B))
      have h2 := hmin B (N A) (m204_trans proper (m204_symm proper h) (hN A))
      apply m204_coord_inj
      apply toLex.injective
      exact le_antisymm
        (not_lt.mp (show ¬ toLex (coordinates (N B)) < toLex (coordinates (N A)) from h1))
        (not_lt.mp (show ¬ toLex (coordinates (N A)) < toLex (coordinates (N B)) from h2))
  refine ⟨N, hN, hmin, key, fun A => (key (N A) A).mpr (m204_symm proper (hN A))⟩
