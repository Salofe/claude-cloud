import OMAStatements.S_mo_307035
import Mathlib

/-! Distinct prime orbits are disjoint, so `passage c x` is the coefficient of the unique prime
orbit through `x` (or zero). Hence `c p` must equal the value of `w` at any point of `p`, which is
well defined by invariance; the finiteness hypothesis makes this a finitely supported function. -/

open OMA.S_mo_307035

namespace OMA.Helpers

variable {X M : Type*} {φ : ℝ → X → X} {π : X → M}

theorem orbit_eq307035 (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    {x y : X} (hx : x ∈ Set.range (fun t => φ t y)) :
    Set.range (fun t => φ t x) = Set.range (fun t => φ t y) := by
  obtain ⟨t, rfl⟩ := hx
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s + t, hadd s t y⟩
  · rintro ⟨s, rfl⟩
    refine ⟨s - t, ?_⟩
    simp only
    rw [← hadd, sub_add_cancel]

theorem pt_spec307035 (p : PrimeOrbit φ π) :
    p.val = Set.range (fun t => φ t (Classical.choose p.2.1)) :=
  (Classical.choose_spec p.2.1).1

theorem mem_iff307035 (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (p : PrimeOrbit φ π) (x : X) (hx : x ∈ p.val) :
    p.val = Set.range (fun t => φ t x) := by
  rw [pt_spec307035 p] at hx ⊢
  exact (orbit_eq307035 h0 hadd hx).symm

theorem uniq307035 (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (p q : PrimeOrbit φ π) (x : X) (hp : x ∈ p.val) (hq : x ∈ q.val) : p = q :=
  Subtype.ext ((mem_iff307035 h0 hadd p x hp).trans (mem_iff307035 h0 hadd q x hq).symm)

theorem passage_mem307035 (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (c : PrimeOrbit φ π →₀ ℕ) (p : PrimeOrbit φ π) (x : X) (hx : x ∈ p.val) :
    passage c x = c p := by
  classical
  unfold passage
  rw [Finsupp.sum, Finset.sum_eq_single p]
  · convert if_pos hx
  · intro q _ hqp
    have : x ∉ q.val := fun hq => hqp (uniq307035 h0 hadd q p x hq hx)
    convert if_neg this
  · intro hp
    rw [Finsupp.notMem_support_iff.mp hp]
    split_ifs <;> rfl

theorem passage_nmem307035 (c : PrimeOrbit φ π →₀ ℕ) (x : X) (hx : ∀ p : PrimeOrbit φ π, x ∉ p.val) :
    passage c x = 0 := by
  classical
  unfold passage
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero (fun q _ => ?_)
  convert if_neg (hx q)

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_307035.main := by
  classical
  intro X M φ π h0 hadd w hw ⟨S, hS⟩
  have mem_self : ∀ p : PrimeOrbit φ π, Classical.choose p.2.1 ∈ p.val := by
    intro p
    exact (Set.ext_iff.mp (OMA.Helpers.pt_spec307035 p) _).mpr ⟨0, h0 _⟩
  have wconst : ∀ (p : PrimeOrbit φ π) (x : X), x ∈ p.val → w x = w (Classical.choose p.2.1) := by
    intro p x hx
    replace hx := (Set.ext_iff.mp (OMA.Helpers.pt_spec307035 p) x).mp hx
    obtain ⟨t, rfl⟩ := hx
    exact hw t _
  have supp : ∀ p : PrimeOrbit φ π, w (Classical.choose p.2.1) ≠ 0 → p ∈ S := by
    intro p hp
    obtain ⟨q, hqS, hq⟩ := hS _ hp
    rw [OMA.Helpers.uniq307035 h0 hadd p q _ (mem_self p) hq]
    exact hqS
  refine ⟨Finsupp.onFinset S (fun p => w (Classical.choose p.2.1)) (fun p hp => supp p hp), ?_, ?_⟩
  · intro x
    by_cases hx : ∃ p : PrimeOrbit φ π, x ∈ p.val
    · obtain ⟨p, hp⟩ := hx
      rw [OMA.Helpers.passage_mem307035 h0 hadd _ p x hp, Finsupp.onFinset_apply,
        wconst p x hp]
    · simp only [not_exists] at hx
      rw [OMA.Helpers.passage_nmem307035 _ x hx]
      by_contra hne
      obtain ⟨q, _, hq⟩ := hS x (Ne.symm hne)
      exact hx q hq
  · intro c hc
    ext p
    rw [Finsupp.onFinset_apply, ← OMA.Helpers.passage_mem307035 h0 hadd c p _ (mem_self p), hc]
