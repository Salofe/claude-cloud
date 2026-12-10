import OMAStatements.S_mo_452736
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_452736

theorem mo452736_sw_x (m : ℕ) (a b i : Fin (m + 3)) :
    sw m a b (x m i) = x m (Equiv.swap a b i) := by
  unfold sw x
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp

theorem mo452736_ext (m : ℕ) (j k : F m →+* F m) (h : ∀ i, j (x m i) = k (x m i)) : j = k := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (R m))
  apply MvPolynomial.ringHom_ext
  · intro r
    have e : ∀ g : R m →+* F m, g (MvPolynomial.C r) = (r : F m) := by
      intro g
      have := RingHom.ext_int (g.comp MvPolynomial.C) (Int.castRingHom (F m))
      simpa using congrArg (fun φ => φ r) this
    rw [e, e]
  · intro i
    exact h i

theorem mo452736_inv (m : ℕ) (a b : Fin (m + 3)) (f : F m) :
    sw m a b (sw m a b f) = f := by
  have := mo452736_ext m (((sw m a b) : F m →+* F m).comp ((sw m a b) : F m →+* F m))
    (RingHom.id (F m)) (fun i => by
      simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, mo452736_sw_x,
        Equiv.swap_apply_self, RingHom.id_apply])
  exact congrArg (fun φ => φ f) this

theorem mo452736_comp3 (m : ℕ) (a b c d e g p q r s u v : Fin (m + 3))
    (hp : ∀ i, Equiv.swap a b (Equiv.swap c d (Equiv.swap e g i)) =
      Equiv.swap p q (Equiv.swap r s (Equiv.swap u v i))) (f : F m) :
    sw m a b (sw m c d (sw m e g f)) = sw m p q (sw m r s (sw m u v f)) := by
  have := mo452736_ext m
    (((sw m a b) : F m →+* F m).comp (((sw m c d) : F m →+* F m).comp ((sw m e g) : F m →+* F m)))
    (((sw m p q) : F m →+* F m).comp (((sw m r s) : F m →+* F m).comp ((sw m u v) : F m →+* F m)))
    (fun i => by
      simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, mo452736_sw_x, hp])
  exact congrArg (fun φ => φ f) this

theorem mo452736_ne (m : ℕ) : (0 : Fin (m + 3)) ≠ 1 ∧ (1 : Fin (m + 3)) ≠ 2 ∧
    (0 : Fin (m + 3)) ≠ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;>
    simp at this <;> (try rw [Nat.mod_eq_of_lt (by omega)] at this) <;> omega

theorem mo452736_x_inj (m : ℕ) (i j : Fin (m + 3)) (h : i ≠ j) : x m i - x m j ≠ 0 := by
  rw [sub_ne_zero]
  intro hx
  unfold x at hx
  exact h (MvPolynomial.X_injective (IsFractionRing.injective (R m) (F m) hx))

theorem mo452736_braid (m : ℕ) (f : F m) :
    sw m 0 1 (sw m 1 2 (sw m 0 1 f)) = sw m 1 2 (sw m 0 1 (sw m 1 2 f)) := by
  obtain ⟨h01, h12, h02⟩ := mo452736_ne m
  apply mo452736_comp3
  intro i
  rcases eq_or_ne i 0 with rfl | h0
  · simp [Equiv.swap_apply_of_ne_of_ne, h01, h12, h02, h01.symm, h12.symm, h02.symm]
  rcases eq_or_ne i 1 with rfl | h1
  · simp [Equiv.swap_apply_of_ne_of_ne, h01, h12, h02, h01.symm, h12.symm, h02.symm]
  rcases eq_or_ne i 2 with rfl | h2
  · simp [Equiv.swap_apply_of_ne_of_ne, h01, h12, h02, h01.symm, h12.symm, h02.symm]
  simp [Equiv.swap_apply_of_ne_of_ne, h0, h1, h2]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_452736.main := by
  intro m f
  obtain ⟨h01, h12, h02⟩ := mo452736_ne m
  have a1 : OMA.S_mo_452736.sw m 0 1 (OMA.S_mo_452736.x m 0) = OMA.S_mo_452736.x m 1 := by
    simp [mo452736_sw_x]
  have a2 : OMA.S_mo_452736.sw m 0 1 (OMA.S_mo_452736.x m 1) = OMA.S_mo_452736.x m 0 := by
    simp [mo452736_sw_x]
  have a3 : OMA.S_mo_452736.sw m 0 1 (OMA.S_mo_452736.x m 2) = OMA.S_mo_452736.x m 2 := by
    simp [mo452736_sw_x, Equiv.swap_apply_of_ne_of_ne, h02.symm, h12.symm]
  have b1 : OMA.S_mo_452736.sw m 1 2 (OMA.S_mo_452736.x m 0) = OMA.S_mo_452736.x m 0 := by
    simp [mo452736_sw_x, Equiv.swap_apply_of_ne_of_ne, h01, h02]
  have b2 : OMA.S_mo_452736.sw m 1 2 (OMA.S_mo_452736.x m 1) = OMA.S_mo_452736.x m 2 := by
    simp [mo452736_sw_x]
  have b3 : OMA.S_mo_452736.sw m 1 2 (OMA.S_mo_452736.x m 2) = OMA.S_mo_452736.x m 1 := by
    simp [mo452736_sw_x]
  have n01 := mo452736_x_inj m 0 1 h01
  have n12 := mo452736_x_inj m 1 2 h12
  have n02 := mo452736_x_inj m 0 2 h02
  unfold OMA.S_mo_452736.d1 OMA.S_mo_452736.d2 OMA.S_mo_452736.dd OMA.S_mo_452736.s1
    OMA.S_mo_452736.s2
  simp only [map_div₀, map_sub, a1, a2, a3, b1, b2, b3, mo452736_inv, mo452736_braid]
  have n10 : OMA.S_mo_452736.x m 1 - OMA.S_mo_452736.x m 0 ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.mpr n01
  have n21 : OMA.S_mo_452736.x m 2 - OMA.S_mo_452736.x m 1 ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.mpr n12
  have n20 : OMA.S_mo_452736.x m 2 - OMA.S_mo_452736.x m 0 ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.mpr n02
  constructor
  · field_simp
    ring
  · field_simp
    ring
