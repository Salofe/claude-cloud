import OMAStatements.S_mo_304746
import Mathlib


namespace OMA.Helpers.Mo304746
open OMA.S_mo_304746

/-- The subalgebra `{(a, a, c)}` of `K × K × K`. -/
def diagB (K : Type) [Field K] : Subalgebra K (K × K × K) where
  carrier := {p | p.1 = p.2.1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_mul, Prod.snd_mul] at *
    rw [ha, hb]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add] at *
    rw [ha, hb]
  algebraMap_mem' := by
    intro r
    simp [Set.mem_setOf_eq]

/-- Swap the first two coordinates. -/
def swap12 (K : Type) [Field K] : (K × K × K) →ₗ[K] (K × K × K) where
  toFun x := (x.2.1, x.1, x.2.2)
  map_add' x y := by simp
  map_smul' c x := by simp

/-- Move the third coordinate to the first slot. -/
def thirdToFirst (K : Type) [Field K] : (K × K × K) →ₗ[K] (K × K × K) where
  toFun x := (x.2.2, 0, 0)
  map_add' x y := by simp
  map_smul' c x := by simp

end OMA.Helpers.Mo304746

open OMA.Helpers.Mo304746 in
theorem OMA.solution : type_of% @OMA.S_mo_304746.main := by
  refine ⟨fun K A _ _ _ B E F G _ _ _ _ _ _ _ _ _ _ _ _ => ⟨?_, ?_, ?_⟩, ?_⟩
  · intro f b x
    exact f.map_smul (b : A) x
  · intro b x
    rfl
  · intro f g hf hg b x
    simp only [LinearMap.comp_apply]
    rw [hf b x, hg b (f x)]
  · intro K _
    refine ⟨diagB K, ⟨swap12 K, ?_, ?_⟩, ⟨thirdToFirst K, ?_⟩⟩
    · rintro ⟨b, hb⟩ x
      have hb' : b.1 = b.2.1 := hb
      obtain ⟨b1, b2, b3⟩ := b
      obtain ⟨x1, x2, x3⟩ := x
      simp only at hb'
      subst hb'
      simp [swap12, Prod.smul_mk, smul_eq_mul]
    · intro h
      have := h (1, 0, 0) (1, 0, 0)
      simp [swap12, smul_eq_mul] at this
    · intro h
      have := h ⟨(0, 0, 1), show (0 : K) = 0 from rfl⟩ (0, 0, 1)
      simp [thirdToFirst, smul_eq_mul] at this
