import OMAStatements.S_mo_146793
import Mathlib

/-! Since `I J ⊆ I ∩ J = 0` and `J I = 0`, the element `e` is a central idempotent with `e J = 0`
and `(1 - e) I = 0`. A separability element of `A/J` lifts (through any section, multiplied by
`e`) to a list whose product sum is `e`, and whose centrality follows by applying the quotient
condition to the balanced map `(x, y) ↦ f (e x̃) (e ỹ)`, which is well defined. Likewise for `A/I`
with `1 - e`. Concatenating the two lists gives a separability element of `B ⊆ A`. -/

open OMA.S_mo_146793

namespace OMA.Helpers

universe u

theorem lift146793 {A : Type u} [Ring A] (B : Subring A) (K : Ideal A) [K.IsTwoSided] (c : A)
    (hc : ∀ x ∈ K, c * x = 0) (hcc : ∀ a, a * c = c * a) (hidem : c * c = c)
    (hS : Sep (B.map (Ideal.Quotient.mk K))) :
    ∃ L : List (A × A), (L.map (fun p => p.1 * p.2)).sum = c ∧
      ∀ (a : A) (G : Type u) [AddCommGroup G] (f : A → A → G), Balanced B f →
        (L.map (fun p => f (a * p.1) p.2)).sum = (L.map (fun p => f p.1 (p.2 * a))).sum := by
  obtain ⟨l, hl1, hl2⟩ := hS
  have hsurj : Function.Surjective (Ideal.Quotient.mk K) := Ideal.Quotient.mk_surjective
  set σ := Function.surjInv hsurj with hσdef
  have hσ : ∀ x, Ideal.Quotient.mk K (σ x) = x := Function.surjInv_eq hsurj
  have hcongr : ∀ x y, Ideal.Quotient.mk K x = Ideal.Quotient.mk K y → c * x = c * y := by
    intro x y h
    have := hc _ (Ideal.Quotient.eq.mp h)
    rw [mul_sub, sub_eq_zero] at this
    exact this
  have hcxcy : ∀ x y : A, c * x * (c * y) = c * (x * y) := by
    intro x y
    rw [← mul_assoc, mul_assoc c x c, hcc x, ← mul_assoc, hidem, mul_assoc]
  refine ⟨l.map (fun p => (c * σ p.1, c * σ p.2)), ?_, ?_⟩
  · rw [List.map_map]
    have e1 : ∀ p ∈ l, ((fun p : A × A => p.1 * p.2) ∘ (fun p => (c * σ p.1, c * σ p.2))) p =
        c * (σ p.1 * σ p.2) := fun p _ => hcxcy _ _
    rw [List.map_congr_left e1, List.sum_map_mul_left]
    have : Ideal.Quotient.mk K (l.map (fun p => σ p.1 * σ p.2)).sum = Ideal.Quotient.mk K 1 := by
      rw [map_list_sum, List.map_map, map_one, ← hl1]
      congr 1
      apply List.map_congr_left
      intro p _
      simp [hσ]
    rw [hcongr _ _ this, mul_one]
  · intro a G _ f hf
    let fK : A ⧸ K → A ⧸ K → G := fun x y => f (c * σ x) (c * σ y)
    have hfK : Balanced (B.map (Ideal.Quotient.mk K)) fK := by
      refine ⟨fun x y z => ?_, fun x y z => ?_, fun b x y => ?_⟩
      · show f (c * σ (x + y)) (c * σ z) = f (c * σ x) (c * σ z) + f (c * σ y) (c * σ z)
        rw [hcongr (σ (x + y)) (σ x + σ y) (by simp [hσ]), mul_add, hf.1]
      · show f (c * σ x) (c * σ (y + z)) = f (c * σ x) (c * σ y) + f (c * σ x) (c * σ z)
        rw [hcongr (σ (y + z)) (σ y + σ z) (by simp [hσ]), mul_add, hf.2.1]
      · obtain ⟨b0, hb0, hbb⟩ := Subring.mem_map.mp b.2
        show f (c * σ (x * b)) (c * σ y) = f (c * σ x) (c * σ (b * y))
        rw [hcongr (σ (x * b)) (σ x * b0) (by simp [hσ, hbb]),
          hcongr (σ (b * y)) (b0 * σ y) (by simp [hσ, hbb]), ← mul_assoc,
          hf.2.2 ⟨b0, hb0⟩ (c * σ x) (c * σ y)]
        congr 1
        show b0 * (c * σ y) = c * (b0 * σ y)
        rw [← mul_assoc, hcc, mul_assoc]
    have key := hl2 (Ideal.Quotient.mk K a) G fK hfK
    rw [List.map_map, List.map_map]
    have eL : ∀ p ∈ l, ((fun p : A × A => f (a * p.1) p.2) ∘ (fun p => (c * σ p.1, c * σ p.2))) p =
        fK (Ideal.Quotient.mk K a * p.1) p.2 := by
      intro p _
      show f (a * (c * σ p.1)) (c * σ p.2) = f (c * σ (Ideal.Quotient.mk K a * p.1)) (c * σ p.2)
      rw [hcongr (σ (Ideal.Quotient.mk K a * p.1)) (a * σ p.1) (by simp [hσ]), ← mul_assoc,
        ← mul_assoc, hcc]
    have eR : ∀ p ∈ l, ((fun p : A × A => f p.1 (p.2 * a)) ∘ (fun p => (c * σ p.1, c * σ p.2))) p =
        fK p.1 (p.2 * Ideal.Quotient.mk K a) := by
      intro p _
      show f (c * σ p.1) (c * σ p.2 * a) = f (c * σ p.1) (c * σ (p.2 * Ideal.Quotient.mk K a))
      rw [hcongr (σ (p.2 * Ideal.Quotient.mk K a)) (σ p.2 * a) (by simp [hσ]), mul_assoc]
    rw [List.map_congr_left eL, List.map_congr_left eR]
    exact key

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_146793.main := by
  intro A _ B I J _ _ hIJ e heB heI heJ hSJ hSI
  have hzero : ∀ x ∈ I, ∀ y ∈ J, x * y = 0 ∧ y * x = 0 := by
    intro x hx y hy
    have h1 : x * y ∈ I ⊓ J := ⟨I.mul_mem_right y hx, J.mul_mem_left x hy⟩
    have h2 : y * x ∈ I ⊓ J := ⟨I.mul_mem_left y hx, J.mul_mem_right x hy⟩
    rw [hIJ] at h1 h2
    exact ⟨h1, h2⟩
  have hcen : ∀ a, a * e = e * a := by
    intro a
    have h1 := (hzero (a * e) (I.mul_mem_left a heI) (1 - e) heJ).2
    have h2 := (hzero (e * a) (I.mul_mem_right a heI) (1 - e) heJ).1
    rw [sub_mul, one_mul, sub_eq_zero] at h1
    rw [mul_sub, mul_one, sub_eq_zero] at h2
    rw [h1, h2, mul_assoc]
  have hidem : e * e = e := by
    have := (hzero e heI (1 - e) heJ).1
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  obtain ⟨LJ, hJ1, hJ2⟩ := OMA.Helpers.lift146793 B J e
    (fun x hx => (hzero e heI x hx).1) hcen hidem hSJ
  obtain ⟨LI, hI1, hI2⟩ := OMA.Helpers.lift146793 B I (1 - e)
    (fun x hx => (hzero x hx (1 - e) heJ).2)
    (fun a => by rw [mul_sub, sub_mul, mul_one, one_mul, hcen])
    (by rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hidem]; abel) hSI
  refine ⟨LJ ++ LI, ?_, fun a G _ f hf => ?_⟩
  · rw [List.map_append, List.sum_append, hJ1, hI1]; abel
  · rw [List.map_append, List.sum_append, List.map_append, List.sum_append, hJ2 a G f hf,
      hI2 a G f hf]
