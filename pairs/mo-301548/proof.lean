import OMAStatements.S_mo_301548
import Mathlib

/-!
Proof idea. Send x to x' + u and y to (p + q x') y'. In characteristic 2 the relations of [a,b) hold:
(x'+u)^2 + (x'+u) = a' + u^2 + u = a, and (w y')^2 = w wbar b' = (p^2 + pq + a' q^2) b' = b, where
y' w = wbar y'. The inverse sends x' to x + u and y' to ((p + q + q u) + q x) y / N; both
composites fix the generators.
-/

namespace OMA.Helpers
open OMA.S_mo_301548

section
variable {k : Type} [Field k] [CharP k 2]

/-- Generators of `[a,b)`. -/
noncomputable def mo301548_X (a b : k) : Quat k a b := RingQuot.mkAlgHom k (Rel k a b) (FreeAlgebra.ι k 0)
noncomputable def mo301548_Y (a b : k) : Quat k a b := RingQuot.mkAlgHom k (Rel k a b) (FreeAlgebra.ι k 1)

theorem mo301548_relX (a b : k) :
    mo301548_X a b * mo301548_X a b + mo301548_X a b = algebraMap k (Quat k a b) a := by
  have := RingQuot.mkAlgHom_rel k (Rel.sqx (k := k) (a := a) (b := b))
  simpa [mo301548_X, map_add, map_mul] using this

theorem mo301548_relY (a b : k) :
    mo301548_Y a b * mo301548_Y a b = algebraMap k (Quat k a b) b := by
  have := RingQuot.mkAlgHom_rel k (Rel.sqy (k := k) (a := a) (b := b))
  simpa [mo301548_Y, map_mul] using this

theorem mo301548_relXY (a b : k) :
    mo301548_X a b * mo301548_Y a b = mo301548_Y a b * mo301548_X a b + mo301548_Y a b := by
  have := RingQuot.mkAlgHom_rel k (Rel.comm (k := k) (a := a) (b := b))
  simpa [mo301548_X, mo301548_Y, map_add, map_mul] using this

theorem mo301548_two {A : Type} [Ring A] [Algebra k A] (z : A) : z + z = 0 := by
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  rw [← two_mul, show (2 : A) = algebraMap k A 2 from (map_ofNat (algebraMap k A) 2).symm, h2,
    map_zero, zero_mul]

theorem mo301548_prod {A : Type} [Ring A] [Algebra k A] (a' : k) (X : A)
    (hX : X * X + X = algebraMap k A a') (r s r' s' : k) :
    (algebraMap k A r + algebraMap k A s * X) * (algebraMap k A r' + algebraMap k A s' * X) =
      algebraMap k A (r * r' + s * s' * a') + algebraMap k A (r * s' + s * r' + s * s') * X := by
  set C := algebraMap k A with hC
  have cm : ∀ (c : k) (Z : A), Z * C c = C c * Z := fun c Z => (Algebra.commutes c Z).symm
  have tw := fun (Z : A) => mo301548_two (k := k) Z
  have eXX : X * X = C a' + X := by rw [← hX, add_assoc, tw, add_zero]
  have t2 : C r * (C s' * X) = C (r * s') * X := by rw [← mul_assoc, ← map_mul]
  have t3 : C s * X * C r' = C (s * r') * X := by rw [mul_assoc, cm, ← mul_assoc, ← map_mul]
  have t4 : C s * X * (C s' * X) = C (s * s' * a') + C (s * s') * X := by
    rw [mul_assoc, ← mul_assoc X, cm, mul_assoc, eXX, ← mul_assoc, ← map_mul, mul_add,
      ← map_mul]
  rw [add_mul, mul_add, mul_add, ← map_mul, t2, t3, t4, map_add, map_add, map_add, add_mul,
    add_mul]
  abel

theorem mo301548_gen {A : Type} [Ring A] [Algebra k A] (a' b' u p q : k) (X Y : A)
    (hX : X * X + X = algebraMap k A a') (hY : Y * Y = algebraMap k A b')
    (hXY : X * Y = Y * X + Y) :
    (X + algebraMap k A u) * (X + algebraMap k A u) + (X + algebraMap k A u) =
        algebraMap k A (a' + (u ^ 2 + u)) ∧
      ((algebraMap k A p + algebraMap k A q * X) * Y) *
          ((algebraMap k A p + algebraMap k A q * X) * Y) =
        algebraMap k A ((p ^ 2 + p * q + a' * q ^ 2) * b') ∧
      (X + algebraMap k A u) * ((algebraMap k A p + algebraMap k A q * X) * Y) =
        ((algebraMap k A p + algebraMap k A q * X) * Y) * (X + algebraMap k A u) +
          (algebraMap k A p + algebraMap k A q * X) * Y := by
  set C := algebraMap k A with hC
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have cm : ∀ (c : k) (Z : A), Z * C c = C c * Z := fun c Z => (Algebra.commutes c Z).symm
  have tw := fun (Z : A) => mo301548_two (k := k) Z
  have negZ : ∀ Z : A, -Z = Z := fun Z => neg_eq_of_add_eq_zero_right (tw Z)
  have eYX : Y * X = X * Y + Y := by
    rw [eq_sub_of_add_eq hXY.symm, sub_eq_add_neg, negZ]
  have eXX : X * X = C a' + X := by rw [← hX, add_assoc, tw, add_zero]
  set W := C p + C q * X with hW
  have hXW : X * W = W * X := by
    rw [hW, mul_add, add_mul, cm, ← mul_assoc X (C q) X, cm, mul_assoc]
  clear_value W
  have hCW : ∀ c : k, C c * W = W * C c := fun c => (cm c W).symm
  have prod : ∀ r s r' s' : k, (C r + C s * X) * (C r' + C s' * X) =
      C (r * r' + s * s' * a') + C (r * s' + s * r' + s * s') * X := by
    intro r s r' s'
    have t2 : C r * (C s' * X) = C (r * s') * X := by rw [← mul_assoc, ← map_mul]
    have t3 : C s * X * C r' = C (s * r') * X := by rw [mul_assoc, cm, ← mul_assoc, ← map_mul]
    have t4 : C s * X * (C s' * X) = C (s * s' * a') + C (s * s') * X := by
      rw [mul_assoc, ← mul_assoc X, cm, mul_assoc, eXX, ← mul_assoc, ← map_mul, mul_add,
        ← map_mul]
    rw [add_mul, mul_add, mul_add, ← map_mul, t2, t3, t4, map_add, map_add, map_add, add_mul,
      add_mul]
    abel
  refine ⟨?_, ?_, ?_⟩
  · calc (X + C u) * (X + C u) + (X + C u)
          = (X * X + X) + (C u * X + C u * X) + (C u * C u + C u) := by
            rw [add_mul, mul_add, mul_add, cm]; abel
      _ = C (a' + (u ^ 2 + u)) := by
            rw [hX, tw, add_zero, ← map_mul, ← map_add, ← map_add, pow_two]
  · set W' := C (p + q) + C q * X with hW'
    have hYW : Y * W = W' * Y := by
      rw [hW, hW', mul_add, ← mul_assoc, cm, cm, mul_assoc, eYX, map_add]
      simp only [add_mul, mul_add, mul_assoc]
      abel
    have hWW' : W * W' = C (p ^ 2 + p * q + a' * q ^ 2) := by
      rw [hW, hW', prod]
      have z : p * q + q * (p + q) + q * q = 0 := by linear_combination (p * q + q * q) * h2
      rw [z, map_zero, zero_mul, add_zero]
      congr 1; ring
    calc (W * Y) * (W * Y) = W * (Y * W) * Y := by simp only [mul_assoc]
      _ = (W * W') * (Y * Y) := by rw [hYW]; simp only [mul_assoc]
      _ = C ((p ^ 2 + p * q + a' * q ^ 2) * b') := by rw [hWW', hY, ← map_mul]
  · have hX2W : (X + C u) * W = W * (X + C u) := by
      rw [add_mul, mul_add, hXW, hCW]
    have hm : (X + C u) * Y = Y * (X + C u) + Y := by
      rw [add_mul, mul_add, eYX, cm u Y]
      rw [show X * Y + Y + C u * Y + Y = X * Y + C u * Y + (Y + Y) by abel, tw, add_zero]
    calc (X + C u) * (W * Y) = W * ((X + C u) * Y) := by rw [← mul_assoc, hX2W, mul_assoc]
      _ = W * (Y * (X + C u)) + W * Y := by rw [hm, mul_add]
      _ = (W * Y) * (X + C u) + W * Y := by simp only [mul_assoc]


theorem mo301548_iso (a b a' b' u p q : k) (hb' : b' ≠ 0)
    (ha : a = a' + (u ^ 2 + u)) (hN : p ^ 2 + p * q + a' * q ^ 2 ≠ 0)
    (hb : b = (p ^ 2 + p * q + a' * q ^ 2) * b') :
    Nonempty (Quat k a b ≃ₐ[k] Quat k a' b') := by
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  set N := p ^ 2 + p * q + a' * q ^ 2 with hNdef
  set p2 := (p + q + q * u) / N with hp2
  set q2 := q / N with hq2
  -- generators
  set X' := mo301548_X a' b'
  set Y' := mo301548_Y a' b'
  set X := mo301548_X a b
  set Y := mo301548_Y a b
  have g1 := mo301548_gen a' b' u p q X' Y' (mo301548_relX a' b') (mo301548_relY a' b')
    (mo301548_relXY a' b')
  have g2 := mo301548_gen a b u p2 q2 X Y (mo301548_relX a b) (mo301548_relY a b)
    (mo301548_relXY a b)
  have ea : a' + (u ^ 2 + u) = a := ha.symm
  have eb : (p ^ 2 + p * q + a' * q ^ 2) * b' = b := hb.symm
  have ea' : a + (u ^ 2 + u) = a' := by rw [ha]; linear_combination (u ^ 2 + u) * h2
  have hα : (p + q + q * u) ^ 2 + (p + q + q * u) * q + a * q ^ 2 = N := by
    rw [ha]
    linear_combination (q ^ 2 + q ^ 2 * u ^ 2 + 2 * q ^ 2 * u + p * q + p * q * u) * h2 - hNdef
  have hpq : p2 ^ 2 + p2 * q2 + a * q2 ^ 2 =
      ((p + q + q * u) ^ 2 + (p + q + q * u) * q + a * q ^ 2) / N ^ 2 := by
    rw [hp2, hq2]; field_simp
  have eb' : (p2 ^ 2 + p2 * q2 + a * q2 ^ 2) * b = b' := by
    rw [hpq, hα, hb]; field_simp
  rw [ea] at g1
  rw [eb] at g1
  rw [ea'] at g2
  rw [eb'] at g2
  -- the two homomorphisms
  let φ : Quat k a b →ₐ[k] Quat k a' b' := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k
    (![X' + algebraMap k _ u, (algebraMap k _ p + algebraMap k _ q * X') * Y'] : Fin 2 → _), by
      intro x y h
      cases h with
      | sqx => simpa using g1.1
      | sqy => simpa using g1.2.1
      | comm => simpa using g1.2.2⟩
  let ψ : Quat k a' b' →ₐ[k] Quat k a b := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k
    (![X + algebraMap k _ u, (algebraMap k _ p2 + algebraMap k _ q2 * X) * Y] : Fin 2 → _), by
      intro x y h
      cases h with
      | sqx => simpa using g2.1
      | sqy => simpa using g2.2.1
      | comm => simpa using g2.2.2⟩
  have φX : φ X = X' + algebraMap k _ u := by
    simp [φ, X, mo301548_X]
  have φY : φ Y = (algebraMap k _ p + algebraMap k _ q * X') * Y' := by
    simp [φ, Y, mo301548_Y]
  have ψX : ψ X' = X + algebraMap k _ u := by
    simp [ψ, X', mo301548_X]
  have ψY : ψ Y' = (algebraMap k _ p2 + algebraMap k _ q2 * X) * Y := by
    simp [ψ, Y', mo301548_Y]
  have tw' := fun (Z : Quat k a' b') => mo301548_two (k := k) Z
  have tw := fun (Z : Quat k a b) => mo301548_two (k := k) Z
  have s1 : (p2 + q2 * u) * p + q2 * q * a' = 1 := by
    rw [hp2, hq2]; field_simp
    linear_combination (p * q * u) * h2 + hNdef
  have s2 : (p2 + q2 * u) * q + q2 * p + q2 * q = 0 := by
    rw [hp2, hq2]; field_simp
    linear_combination (p * q + q ^ 2 + q ^ 2 * u) * h2
  have s3 : (p + q * u) * p2 + q * q2 * a = 1 := by
    rw [hp2, hq2, ha]; field_simp
    linear_combination (p * q * u + q ^ 2 * u + q ^ 2 * u ^ 2) * h2 + hNdef
  have s4 : (p + q * u) * q2 + q * p2 + q * q2 = 0 := by
    rw [hp2, hq2]; field_simp
    linear_combination (p * q + q ^ 2 * u + q ^ 2) * h2
  refine ⟨AlgEquiv.ofAlgHom φ ψ ?_ ?_⟩
  · apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext i
    fin_cases i
    · change φ (ψ X') = X'
      rw [ψX, map_add, φX, AlgHom.commutes, add_assoc, tw', add_zero]
    · change φ (ψ Y') = Y'
      rw [ψY, map_mul, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, φX, φY]
      have e : algebraMap k (Quat k a' b') p2 + algebraMap k _ q2 * (X' + algebraMap k _ u) =
          algebraMap k _ (p2 + q2 * u) + algebraMap k _ q2 * X' := by
        rw [mul_add, ← map_mul, map_add]; abel
      rw [e, ← mul_assoc, mo301548_prod a' X' (mo301548_relX a' b'), s1, s2, map_zero, zero_mul,
        add_zero, map_one, one_mul]
  · apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext i
    fin_cases i
    · change ψ (φ X) = X
      rw [φX, map_add, ψX, AlgHom.commutes, add_assoc, tw, add_zero]
    · change ψ (φ Y) = Y
      rw [φY, map_mul, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, ψX, ψY]
      have e : algebraMap k (Quat k a b) p + algebraMap k _ q * (X + algebraMap k _ u) =
          algebraMap k _ (p + q * u) + algebraMap k _ q * X := by
        rw [mul_add, ← map_mul, map_add]; abel
      rw [e, ← mul_assoc, mo301548_prod a X (mo301548_relX a b), s3, s4, map_zero, zero_mul,
        add_zero, map_one, one_mul]

theorem mo301548_main : type_of% @OMA.S_mo_301548.main := by
  intro k _ _ a b a' b' u p q _ hb' ha hN hb
  exact mo301548_iso a b a' b' u p q hb' ha hN hb


end
end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_301548.main := OMA.Helpers.mo301548_main
