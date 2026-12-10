import OMAStatements.S_mo_208746
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_208746

theorem m208_not_zero (E : Type) [Group E] : ¬ HasNontrivialRep E 0 := by
  rintro ⟨ρ, g, v, h⟩
  exact h (Subsingleton.elim _ _)

/-- The sign character of the second factor, as a one-dimensional representation. -/
noncomputable def m208Sign (G : Type) [Group G] :
    Representation ℂ (G × Equiv.Perm (Fin 3)) (Fin 1 → ℂ) :=
  (algebraMap ℂ (Module.End ℂ (Fin 1 → ℂ))).toMonoidHom.comp
    ((Units.coeHom ℂ).comp ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp
      (Equiv.Perm.sign.comp (MonoidHom.snd G (Equiv.Perm (Fin 3))))))

theorem m208Sign_apply (G : Type) [Group G] (g : G × Equiv.Perm (Fin 3)) (v : Fin 1 → ℂ) :
    m208Sign G g v = ((Equiv.Perm.sign g.2 : ℤ) : ℂ) • v := by
  ext i
  simp [m208Sign]

end OMA.Helpers

open OMA.Helpers OMA.S_mo_208746 in
theorem OMA.solution : type_of% @OMA.S_mo_208746.main := by
  intro G _ _ d hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact m208_not_zero G hd.1
  constructor
  · rintro ⟨E, _, _, π, -, -, k, hk, hrep⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact m208_not_zero E hrep
    omega
  · intro h1
    refine ⟨G × Equiv.Perm (Fin 3), inferInstance, inferInstance,
      MonoidHom.fst G (Equiv.Perm (Fin 3)), Prod.fst_surjective, ?_, 1, h1, ?_⟩
    · intro hle
      have hmem : ((1 : G), Equiv.swap (0 : Fin 3) 1) ∈ (MonoidHom.fst G (Equiv.Perm (Fin 3))).ker :=
        MonoidHom.mem_ker.mpr rfl
      have hc := Subgroup.mem_center_iff.mp (hle hmem) ((1 : G), Equiv.swap (1 : Fin 3) 2)
      have : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = Equiv.swap 0 1 * Equiv.swap 1 2 := by
        have := congrArg Prod.snd hc
        simpa using this
      revert this
      decide
    · refine ⟨m208Sign G, ((1 : G), Equiv.swap (0 : Fin 3) 1), fun _ => 1, ?_⟩
      rw [m208Sign_apply]
      intro h
      have := congrFun h 0
      simp at this
      norm_num at this
