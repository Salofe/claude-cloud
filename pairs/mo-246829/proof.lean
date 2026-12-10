import OMAStatements.S_mo_246829
import Mathlib

namespace OMA.Helpers.ConeGluing246829

open OMA.S_mo_246829

theorem vertex_equiv {n : ℕ} (p : ZMod n → ZMod n) (r : ZMod n → Bool) :
    Equivalence (Vertex p r) := Relation.EqvGen.is_equivalence _

theorem cone_all {n : ℕ} [NeZero n] (p : ZMod n → ZMod n) (r : ZMod n → Bool) (θ : ZMod n → ℝ)
    (i : ZMod n) (h : ∀ j, Vertex p r i j) : ConeAngle p r θ i = ∑ j, θ j := by
  classical
  unfold ConeAngle
  congr 1
  ext j; simp [h j]

theorem part1 {n : ℕ} [NeZero n] (θ : ZMod n → ℝ) (hθ : ∀ i, 0 < θ i)
    (hsum : (∑ i, θ i) = 2 * Real.pi) (p : ZMod n → ZMod n) (r : ZMod n → Bool) :
    (∀ i, ConeAngle p r θ i = 2 * Real.pi) ↔ ∀ i j, Vertex p r i j := by
  classical
  have E := vertex_equiv p r
  constructor
  · intro hc i j
    by_contra hij
    let Si := Finset.univ.filter (Vertex p r i)
    let Sj := Finset.univ.filter (Vertex p r j)
    have hdis : Disjoint Si Sj := by
      rw [Finset.disjoint_left]
      intro k hk hk'
      simp only [Si, Sj, Finset.mem_filter] at hk hk'
      exact hij (E.trans hk.2 (E.symm hk'.2))
    have hci : ∑ k ∈ Si, θ k = 2 * Real.pi := by
      have := hc i; unfold ConeAngle at this; convert this
    have hcj : ∑ k ∈ Sj, θ k = 2 * Real.pi := by
      have := hc j; unfold ConeAngle at this; convert this
    have hle : ∑ k ∈ Si ∪ Sj, θ k ≤ ∑ k, θ k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => (hθ k).le)
    rw [Finset.sum_union hdis, hci, hcj, hsum] at hle
    linarith [Real.pi_pos]
  · intro h i
    rw [cone_all p r θ i (h i), hsum]


theorem cop (g : ℕ) : Nat.Coprime (2 * g + 1) (4 * g) := by
  have h2 : Nat.Coprime (2 * g + 1) 2 := by
    rw [Nat.coprime_two_right]; exact odd_two_mul_add_one g
  have h4 : Nat.Coprime (2 * g + 1) 4 := by
    have := Nat.Coprime.pow_right 2 h2; simpa using this
  have hg : Nat.Coprime (2 * g + 1) g := by
    rw [show 2 * g + 1 = 1 + g * 2 by ring, Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left g
  exact Nat.Coprime.mul_right h4 hg

theorem all_related (g : ℕ) [NeZero g] (p : ZMod (4 * g) → ZMod (4 * g))
    (hp : ∀ k, p k = k + ((2 * g : ℕ) : ZMod (4 * g))) :
    ∀ i j, Vertex p (fun _ => true) i j := by
  have step : ∀ k, Vertex p (fun _ => true) k (k + ((2 * g + 1 : ℕ) : ZMod (4 * g))) := by
    intro k
    apply Relation.EqvGen.rel
    refine ⟨k, Or.inl ⟨rfl, ?_⟩⟩
    simp only [if_true, hp]; push_cast; ring
  have E := vertex_equiv p (fun _ => true)
  have iter : ∀ (m : ℕ) i, Vertex p (fun _ => true) i (i + (m : ZMod (4 * g)) * ((2 * g + 1 : ℕ) : ZMod (4 * g))) := by
    intro m
    induction m with
    | zero => intro i; simpa using E.refl i
    | succ m ih =>
      intro i
      have h1 := ih i
      have h2 := step (i + (m : ZMod (4 * g)) * ((2 * g + 1 : ℕ) : ZMod (4 * g)))
      have : i + (m : ZMod (4 * g)) * ((2 * g + 1 : ℕ) : ZMod (4 * g)) + ((2 * g + 1 : ℕ) : ZMod (4 * g))
          = i + ((m + 1 : ℕ) : ZMod (4 * g)) * ((2 * g + 1 : ℕ) : ZMod (4 * g)) := by push_cast; ring
      rw [this] at h2
      exact E.trans h1 h2
  intro i j
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime (2 * g + 1) (4 * g)).mpr (cop g)
  have := iter ((j - i) * (u⁻¹ : (ZMod (4 * g))ˣ)).val i
  rw [ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one, add_sub_cancel] at this
  exact this

end OMA.Helpers.ConeGluing246829

open OMA.Helpers.ConeGluing246829 OMA.S_mo_246829 in
theorem OMA.solution : type_of% @OMA.S_mo_246829.main := by
  intro g _ θ hθ hsum
  refine ⟨fun p r _ _ _ => part1 θ hθ hsum p r, ?_⟩
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  let p : ZMod (4 * g) → ZMod (4 * g) := fun k => k + ((2 * g : ℕ) : ZMod (4 * g))
  have h2g : ((2 * g : ℕ) : ZMod (4 * g)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro k
    simp only [p]
    rw [add_assoc, show ((2 * g : ℕ) : ZMod (4 * g)) + ((2 * g : ℕ) : ZMod (4 * g)) =
      ((4 * g : ℕ) : ZMod (4 * g)) by push_cast; ring, ZMod.natCast_self, add_zero]
  · intro k h
    simp only [p] at h
    exact h2g (by simpa using h)
  · intro k
    simp only [p, add_sub_cancel_left, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  · intro i
    rw [cone_all p _ θ i (all_related g p (fun k => rfl) i), hsum]

