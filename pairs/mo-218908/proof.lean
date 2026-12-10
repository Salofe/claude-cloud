import OMAStatements.S_mo_218908
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_218908

/-- The concrete operations of a RingData satisfying IsCommRing form a Mathlib commutative ring. -/
def m218Ring {R : Type} (Rg : RingData R) (h : IsCommRing Rg) : CommRing R where
  add := Rg.add
  zero := Rg.zero
  neg := Rg.neg
  mul := Rg.mul
  one := Rg.one
  add_assoc := h.1
  zero_add := h.2.1
  add_zero := h.2.2.1
  add_comm := h.2.2.2.1
  neg_add_cancel := fun a => by
    show Rg.add (Rg.neg a) a = Rg.zero
    rw [h.2.2.2.1]; exact h.2.2.2.2.1 a
  mul_assoc := h.2.2.2.2.2.1
  one_mul := h.2.2.2.2.2.2.1
  mul_one := fun a => by
    show Rg.mul a Rg.one = a
    rw [h.2.2.2.2.2.2.2.2.1]; exact h.2.2.2.2.2.2.1 a
  zero_mul := fun a => by
    show Rg.mul Rg.zero a = Rg.zero
    rw [h.2.2.2.2.2.2.2.2.1]; exact h.2.2.2.2.2.2.2.1 a
  mul_zero := h.2.2.2.2.2.2.2.1
  mul_comm := h.2.2.2.2.2.2.2.2.1
  left_distrib := fun a b c => by
    show Rg.mul a (Rg.add b c) = Rg.add (Rg.mul a b) (Rg.mul a c)
    rw [h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.2.1 b,
      h.2.2.2.2.2.2.2.2.1 c]
  right_distrib := h.2.2.2.2.2.2.2.2.2
  nsmul := @nsmulRec R ⟨Rg.zero⟩ ⟨Rg.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec R ⟨Rg.zero⟩ ⟨Rg.add⟩ ⟨Rg.neg⟩ (@nsmulRec R ⟨Rg.zero⟩ ⟨Rg.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem m218_char3 {R : Type} (Rg : RingData R) (h : IsCommRing Rg)
    (hc : ∀ z : R, Rg.add (Rg.add z z) z = Rg.zero) :
    (∀ x y : R,
          (fDual Rg (x, Rg.one) (y, Rg.zero)).2 = Rg.zero ∧
          (fDual Rg (x, Rg.zero) (y, Rg.one)).2 = Rg.add y y) ∧
        (Rg.one ≠ Rg.zero → Rg.neg Rg.one ≠ Rg.zero) ∧
        (∀ a : R,
          fMap Rg (Rg.neg a) Rg.zero = Rg.mul a (Rg.mul a a) ∧
          (fDual Rg (Rg.neg a, Rg.one) (Rg.zero, Rg.zero)).2 = Rg.zero ∧
          (fDual Rg (Rg.neg a, Rg.zero) (Rg.zero, Rg.one)).2 = Rg.zero) := by
  letI := m218Ring Rg h
  have hc' : ∀ z : R, z + z + z = 0 := hc
  have d1 : ∀ x y : R, (fDual Rg (x, Rg.one) (y, Rg.zero)).2 = 0 := by
    intro x y
    show y * 0 + 0 * y + -(x * (x * 1 + 1 * x) + 1 * (x * x)) = 0
    linear_combination -(hc' (x * x))
  have d2 : ∀ x y : R, (fDual Rg (x, Rg.zero) (y, Rg.one)).2 = y + y := by
    intro x y
    show y * 1 + 1 * y + -(x * (x * 0 + 0 * x) + 0 * (x * x)) = y + y
    ring
  refine ⟨fun x y => ⟨d1 x y, d2 x y⟩, ?_, fun a => ⟨?_, d1 _ _, ?_⟩⟩
  · intro h1 h2
    apply h1
    have : (-1 : R) = 0 := h2
    have h3 : (1 : R) = 0 := by linear_combination -this
    exact h3
  · show 0 * 0 + -(-a * (-a * -a)) = a * (a * a)
    ring
  · rw [d2]; show (0 : R) + 0 = 0; ring

theorem m218_char2 {R : Type} (Rg : RingData R) (h : IsCommRing Rg)
    (hc : ∀ z : R, Rg.add z z = Rg.zero) :
    (∀ x y : R,
          (fDual Rg (x, Rg.one) (y, Rg.zero)).2 = Rg.neg (Rg.mul x x) ∧
          (fDual Rg (x, Rg.zero) (y, Rg.one)).2 = Rg.zero) ∧
        (∀ b : R,
          fMap Rg Rg.zero b = Rg.mul b b ∧
          (fDual Rg (Rg.zero, Rg.one) (b, Rg.zero)).2 = Rg.zero ∧
          (fDual Rg (Rg.zero, Rg.zero) (b, Rg.one)).2 = Rg.zero) := by
  letI := m218Ring Rg h
  have hc' : ∀ z : R, z + z = 0 := hc
  have d1 : ∀ x y : R, (fDual Rg (x, Rg.one) (y, Rg.zero)).2 = -(x * x) := by
    intro x y
    show y * 0 + 0 * y + -(x * (x * 1 + 1 * x) + 1 * (x * x)) = -(x * x)
    linear_combination -(hc' (x * x))
  have d2 : ∀ x y : R, (fDual Rg (x, Rg.zero) (y, Rg.one)).2 = 0 := by
    intro x y
    show y * 1 + 1 * y + -(x * (x * 0 + 0 * x) + 0 * (x * x)) = 0
    linear_combination hc' y
  refine ⟨fun x y => ⟨d1 x y, d2 x y⟩, fun b => ⟨?_, ?_, d2 _ _⟩⟩
  · show b * b + -(0 * (0 * 0)) = b * b
    ring
  · rw [d1]; show -((0 : R) * 0) = 0; ring

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_218908.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨fun Rg h hc => m218_char3 Rg h hc, ?_⟩,
    ⟨fun Rg h hc => m218_char2 Rg h hc, ?_⟩⟩
  · intro x y
    constructor
    · show y * 0 + 0 * y + -(x * (x * 1 + 1 * x) + 1 * (x * x)) = -3 * (x * x)
      ring
    · show y * 1 + 1 * y + -(x * (x * 0 + 0 * x) + 0 * (x * x)) = 2 * y
      ring
  · intro x y
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have : x * x = 0 := by linarith
        exact mul_self_eq_zero.mp this
      · linarith
    · rintro ⟨rfl, rfl⟩
      simp
  · intro t0 x y ht hf hd
    obtain ⟨h1, h2⟩ := hd
    have hx : x = 0 := mul_self_eq_zero.mp (by linarith)
    have hy : y = 0 := by linarith
    apply ht
    rw [← hf, hx, hy]
    rfl
  · intro hh
    unfold OMA.S_mo_218908.cubeCoeff2F3
    generalize hh 0 = a
    generalize hh 1 = b
    generalize hh 2 = c
    revert a b c
    decide
  · intro hh
    unfold OMA.S_mo_218908.sqCoeff3F2
    generalize hh 0 = a
    generalize hh 1 = b
    generalize hh 2 = c
    generalize hh 3 = d
    revert a b c d
    decide
