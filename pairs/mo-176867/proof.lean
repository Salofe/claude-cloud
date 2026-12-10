import OMAStatements.S_mo_176867
import Mathlib

/-! The canonical map `C ⊗ C → End(V ⊗ V)` for `x₀ = diag(0, 2)` on `(ℤ/4)²`. Its image commutes with
`x₀ ⊗ 1` and `1 ⊗ x₀` (checked on pure tensors). It is not injective: `u = 2 E₁₂` lies in the
centralizer, `u ⊗ u` maps to `4 (E₁₂ ⊗ E₁₂) = 0`, but `u ⊗ u ≠ 0`, detected by the bilinear form
`(x, y) ↦ (x₁₂ / 2)(y₁₂ / 2)` with values in `ℤ/2`. -/

namespace OMA.Helpers.MO176867

open OMA.S_mo_176867 TensorProduct

abbrev V := Fin 2 → ZMod 4
abbrev C := Subalgebra.centralizer (ZMod 4) ({x₀} : Set (Module.End (ZMod 4) V))

theorem canon_tmul (f g : C) : canon {x₀} {x₀} (f ⊗ₜ g) = TensorProduct.map f.1 g.1 := by
  simp [canon, TensorProduct.homTensorHomMap_apply]

theorem comm_x₀ (f : C) (v : V) : x₀ (f.1 v) = f.1 (x₀ v) := by
  have h := (Subalgebra.mem_centralizer_iff (ZMod 4)).mp f.2 x₀ (Set.mem_singleton _)
  exact congrArg (fun e : Module.End (ZMod 4) V => e v) h

def e1 : V := Pi.single 1 1

theorem x₀_e1 : x₀ e1 = (2 : ZMod 4) • e1 := by
  ext i; fin_cases i <;> simp [x₀, e1, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem x₀_apply0 (v : V) : x₀ v 0 = 0 := by
  simp [x₀, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The `(1,2)` entry of an element of the centralizer is `0` or `2`. -/
theorem entry_two (f : C) : 2 * f.1 e1 0 = 0 := by
  have h := comm_x₀ f e1
  rw [x₀_e1, map_smul] at h
  have h0 := congrArg (fun v : V => v 0) h
  simp only [x₀_apply0, Pi.smul_apply, smul_eq_mul] at h0
  exact h0.symm

def half (a : ZMod 4) : ZMod 2 := ((a.val / 2 : ℕ) : ZMod 2)

theorem half_add : ∀ a b : ZMod 4, 2 * a = 0 → 2 * b = 0 → half (a + b) = half a + half b := by
  decide

theorem half_mul : ∀ r a : ZMod 4, 2 * a = 0 →
    half (r * a) = (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) r) * half a := by
  decide

def alpha (f : C) : ZMod 2 := half (f.1 e1 0)

theorem alpha_add (f g : C) : alpha (f + g) = alpha f + alpha g := by
  unfold alpha
  have := half_add _ _ (entry_two f) (entry_two g)
  simpa using this

theorem alpha_smul (r : ZMod 4) (f : C) :
    alpha (r • f) = (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) r) * alpha f := by
  unfold alpha
  have := half_mul r _ (entry_two f)
  simpa using this

def N : Matrix (Fin 2) (Fin 2) (ZMod 4) := !![0, 2; 0, 0]
def E : Matrix (Fin 2) (Fin 2) (ZMod 4) := !![0, 1; 0, 0]

theorem N_comm : !![(0 : ZMod 4), 0; 0, 2] * N = N * !![(0 : ZMod 4), 0; 0, 2] := by decide

theorem uMem : Matrix.toLin' N ∈ C := by
  rw [Subalgebra.mem_centralizer_iff]
  intro g hg
  rw [Set.mem_singleton_iff] at hg
  subst hg
  simp only [x₀, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, N_comm]

def u : C := ⟨Matrix.toLin' N, uMem⟩

theorem N_eq : N = (2 : ZMod 4) • E := by decide

theorem canon_u : canon {x₀} {x₀} (u ⊗ₜ u) = 0 := by
  rw [canon_tmul]
  show TensorProduct.map (Matrix.toLin' N) (Matrix.toLin' N) = 0
  rw [N_eq, map_smul, TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul]
  have : (2 : ZMod 4) * 2 = 0 := by decide
  rw [this, zero_smul]

theorem alpha_u : alpha u = 1 := by
  simp [alpha, u, half, N, e1, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  decide

theorem tmul_ne : (u ⊗ₜ[ZMod 4] u : C ⊗[ZMod 4] C) ≠ 0 := by
  letI : Module (ZMod 4) (ZMod 2) := Module.compHom (ZMod 2) (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2))
  let β : C →ₗ[ZMod 4] C →ₗ[ZMod 4] ZMod 2 :=
    LinearMap.mk₂ (ZMod 4) (fun x y => alpha x * alpha y)
      (fun x x' y => by rw [alpha_add, add_mul])
      (fun r x y => by
        rw [alpha_smul, mul_assoc]; rfl)
      (fun x y y' => by rw [alpha_add, mul_add])
      (fun r x y => by
        rw [alpha_smul, mul_left_comm]; rfl)
  intro h
  have h2 := congrArg (TensorProduct.lift β) h
  rw [TensorProduct.lift.tmul, map_zero] at h2
  simp only [β, LinearMap.mk₂_apply, alpha_u, mul_one] at h2
  exact absurd h2 (by decide)

end OMA.Helpers.MO176867

open OMA.S_mo_176867 OMA.Helpers.MO176867 TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_176867.main := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      rw [canon_tmul, Subalgebra.mem_centralizer_iff]
      rintro e (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · rw [Set.mem_singleton_iff] at hx; subst hx
        apply TensorProduct.ext'
        intro v w
        simp [Module.End.mul_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul, comm_x₀]
      · rw [Set.mem_singleton_iff] at hy; subst hy
        apply TensorProduct.ext'
        intro v w
        simp [Module.End.mul_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul, comm_x₀]
    | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
  · intro hinj
    apply tmul_ne
    apply hinj
    rw [canon_u, map_zero]
