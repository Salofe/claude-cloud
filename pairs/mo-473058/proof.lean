import OMAStatements.S_mo_473058
import Mathlib


namespace OMA.Helpers

open unitInterval

noncomputable def m473T (t : I) : I :=
  ⟨min 1 (min (3 * (t : ℝ)) (3 - 3 * (t : ℝ))), by
    have h0 := t.2.1
    have h1 := t.2.2
    constructor
    · exact le_min zero_le_one (le_min (by linarith) (by linarith))
    · exact min_le_left _ _⟩

lemma m473T_cont : Continuous m473T :=
  Continuous.subtype_mk (by fun_prop) _

noncomputable def m473F (p : I × I) : I × I := (p.2, m473T p.1)

lemma m473F_cont : Continuous m473F :=
  continuous_snd.prodMk (m473T_cont.comp continuous_fst)

lemma m473_surj0 (b : I) : ∃ x : I, (x : ℝ) ≤ 1 / 3 ∧ m473T x = b := by
  have h0 := b.2.1
  have h1 := b.2.2
  refine ⟨⟨(b : ℝ) / 3, ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
  · show (b : ℝ) / 3 ≤ 1 / 3
    linarith
  · apply Subtype.ext
    show min 1 (min (3 * ((b : ℝ) / 3)) (3 - 3 * ((b : ℝ) / 3))) = b
    have e1 : min (3 * ((b : ℝ) / 3)) (3 - 3 * ((b : ℝ) / 3)) = b := by
      rw [min_eq_left (by linarith)]; ring
    rw [e1, min_eq_right h1]

lemma m473_surj1 (b : I) : ∃ x : I, 2 / 3 ≤ (x : ℝ) ∧ m473T x = b := by
  have h0 := b.2.1
  have h1 := b.2.2
  refine ⟨⟨1 - (b : ℝ) / 3, ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
  · show 2 / 3 ≤ 1 - (b : ℝ) / 3
    linarith
  · apply Subtype.ext
    show min 1 (min (3 * (1 - (b : ℝ) / 3)) (3 - 3 * (1 - (b : ℝ) / 3))) = b
    have e1 : min (3 * (1 - (b : ℝ) / 3)) (3 - 3 * (1 - (b : ℝ) / 3)) = b := by
      rw [min_eq_right (by linarith)]; ring
    rw [e1, min_eq_right h1]

def m473J : Fin 2 → Set (I × I) :=
  ![{p | (p.1 : ℝ) ≤ 1 / 3}, {p | 2 / 3 ≤ (p.1 : ℝ)}]

lemma m473_image (i : Fin 2) : m473F '' (m473J i) = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨a, b⟩
  fin_cases i
  · obtain ⟨x, hx, hT⟩ := m473_surj0 b
    exact ⟨(x, a), hx, by simp [m473F, hT]⟩
  · obtain ⟨x, hx, hT⟩ := m473_surj1 b
    exact ⟨(x, a), hx, by simp [m473F, hT]⟩

lemma m473_horseshoe : OMA.S_mo_473058.HasHorseshoe m473F := by
  refine ⟨2, le_rfl, m473J, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨(isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).isCompact, ?_⟩
      refine ⟨(0, 0), ?_⟩
      show ((0 : I), (0 : I)) ∈ interior {p : I × I | (p.1 : ℝ) ≤ 1 / 3}
      refine interior_maximal (t := {p : I × I | (p.1 : ℝ) < 1 / 3}) ?_ ?_ ?_
      · intro p (hp : (p.1 : ℝ) < 1 / 3)
        exact le_of_lt hp
      · exact isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
      · show ((0 : I) : ℝ) < 1 / 3
        norm_num
    · refine ⟨(isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).isCompact, ?_⟩
      refine ⟨(1, 1), ?_⟩
      show ((1 : I), (1 : I)) ∈ interior {p : I × I | 2 / 3 ≤ (p.1 : ℝ)}
      refine interior_maximal (t := {p : I × I | 2 / 3 < (p.1 : ℝ)}) ?_ ?_ ?_
      · intro p (hp : 2 / 3 < (p.1 : ℝ))
        exact le_of_lt hp
      · exact isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
      · show (2 : ℝ) / 3 < ((1 : I) : ℝ)
        norm_num
  · have hd : Disjoint (m473J 0) (m473J 1) := by
      rw [Set.disjoint_left]
      intro p h0 h1
      have a : (p.1 : ℝ) ≤ 1 / 3 := h0
      have b : 2 / 3 ≤ (p.1 : ℝ) := h1
      linarith
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Disjoint.mono interior_subset interior_subset hd
    · exact Disjoint.mono interior_subset interior_subset hd.symm
    · exact absurd rfl hij
  · intro q _
    rw [Set.mem_iInter]
    intro i
    rw [m473_image i]
    trivial

lemma m473_not_tri : OMA.S_mo_473058.GenuinelyNotTriangular m473F := by
  rintro ⟨K, _, ⟨p, hp⟩, G, ⟨f, g, _, _, hG⟩, hEq⟩
  set S : Set I := {y | (p.1, y) ∈ interior K} with hSdef
  have hSo : IsOpen S :=
    isOpen_interior.preimage (continuous_const.prodMk continuous_id)
  have key : ∀ y ∈ S, y = f p.1 := by
    intro y hy
    have h := hEq (interior_subset hy)
    rw [hG] at h
    exact congrArg Prod.fst h
  have hpS : p.2 ∈ S := by
    show (p.1, p.2) ∈ interior K
    exact hp
  have hS : S = {f p.1} := by
    ext y
    constructor
    · intro hy
      exact key y hy
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy, ← key p.2 hpS]
      exact hpS
  have hcl : IsClopen S := ⟨by rw [hS]; exact isClosed_singleton, hSo⟩
  rcases isClopen_iff.mp hcl with h | h
  · rw [h] at hpS
    exact hpS
  · have h0 : (0 : I) ∈ S := by rw [h]; trivial
    have h1 : (1 : I) ∈ S := by rw [h]; trivial
    have e : (0 : I) = 1 := (key 0 h0).trans (key 1 h1).symm
    have e' := congrArg Subtype.val e
    norm_num at e'

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_473058.main :=
  ⟨OMA.Helpers.m473F, OMA.Helpers.m473F_cont, OMA.Helpers.m473_horseshoe,
    OMA.Helpers.m473_not_tri⟩
