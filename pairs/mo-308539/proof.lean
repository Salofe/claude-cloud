import OMAStatements.S_mo_308539
import Mathlib

namespace OMA.Helpers

variable {G : Type*} [Group G]

theorem mo308539_central {z : G} (hz : z ∈ Subgroup.center G) (g : G) : g * z = z * g :=
  Subgroup.mem_center_iff.mp hz g

theorem mo308539_mk_central {z : G} (hz : z ∈ Subgroup.center G) :
    QuotientGroup.mk' (Subgroup.center G) z = 1 :=
  (QuotientGroup.eq_one_iff z).mpr hz

theorem mo308539_c_eq (s : G ⧸ Subgroup.center G → G)
    (c : G ⧸ Subgroup.center G → G ⧸ Subgroup.center G → Subgroup.center G)
    (hc : ∀ x y, s x * s y = (c x y : G) * s (x * y)) (x y : G ⧸ Subgroup.center G) :
    (c x y : G) = s x * s y * (s (x * y))⁻¹ := by
  rw [hc]; group

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_308539.main := by
  intro G _ α s hs c hc
  have hs' : ∀ x, QuotientGroup.mk' (Subgroup.center G) (s x) = x := hs
  constructor
  · rintro ⟨F, hF⟩
    have hmap : (Subgroup.center G).map (F : G →* G) = Subgroup.center G := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        have h1 := hF ⟨z, hz⟩
        show F z ∈ _
        rw [h1]
        exact (α ⟨z, hz⟩).2
      · intro hy
        refine ⟨(α.symm ⟨y, hy⟩ : G), (α.symm ⟨y, hy⟩).2, ?_⟩
        have h1 := hF (α.symm ⟨y, hy⟩)
        simp only [MulEquiv.apply_symm_apply] at h1
        exact h1
    let β := QuotientGroup.congr (Subgroup.center G) (Subgroup.center G) F hmap
    have hβ : ∀ g : G, β (QuotientGroup.mk' (Subgroup.center G) g) =
        QuotientGroup.mk' (Subgroup.center G) (F g) := fun g =>
      QuotientGroup.congr_mk _ _ F hmap g
    have tmem : ∀ x, F (s x) * (s (β x))⁻¹ ∈ Subgroup.center G := by
      intro x
      rw [← QuotientGroup.eq_one_iff]
      have e1 := hβ (s x)
      rw [hs'] at e1
      have e2 := hs' (β x)
      simp only [QuotientGroup.mk'_apply] at e1 e2
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← e1, e2, mul_inv_cancel]
    refine ⟨β, fun x => ⟨F (s x) * (s (β x))⁻¹, tmem x⟩, fun x y => Subtype.ext ?_⟩
    simp only [Subgroup.coe_mul]
    rw [← hF, mo308539_c_eq s c hc (β x) (β y), ← map_mul β]
    have e : F (c x y) * F (s (x * y)) = F (s x) * F (s y) := by
      rw [← map_mul, ← hc, map_mul]
    have hT := mo308539_central (tmem y) (s (β x))⁻¹
    calc F (c x y) * (F (s (x * y)) * (s (β (x * y)))⁻¹)
        = (F (c x y) * F (s (x * y))) * (s (β (x * y)))⁻¹ := by group
      _ = F (s x) * F (s y) * (s (β (x * y)))⁻¹ := by rw [e]
      _ = F (s x) * ((s (β x))⁻¹ * (F (s y) * (s (β y))⁻¹)) * (s (β x) * s (β y) *
            (s (β (x * y)))⁻¹) := by
          rw [hT]; group
      _ = F (s x) * (s (β x))⁻¹ * (F (s y) * (s (β y))⁻¹) * (s (β x) * s (β y) *
            (s (β (x * y)))⁻¹) := by group
  · rintro ⟨β, t, ht⟩
    set P := QuotientGroup.mk' (Subgroup.center G) with hP
    have hsP : ∀ x, P (s x) = x := hs'
    have zmem : ∀ g : G, g * (s (P g))⁻¹ ∈ Subgroup.center G := by
      intro g
      rw [← QuotientGroup.eq_one_iff]
      have e := hsP (P g)
      simp only [hP, QuotientGroup.mk'_apply] at e ⊢
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, e, mul_inv_cancel]
    have Pc : ∀ {w : G}, w ∈ Subgroup.center G → P w = 1 := fun hw =>
      mo308539_mk_central hw
    let z : G → Subgroup.center G := fun g => ⟨g * (s (P g))⁻¹, zmem g⟩
    have hz : ∀ g, (z g : G) * s (P g) = g := by intro g; simp [z]
    let F₀ : G → G := fun g => (α (z g) : G) * (t (P g) : G) * s (β (P g))
    have hzmul : ∀ g h, z (g * h) = z g * z h * c (P g) (P h) := by
      intro g h
      apply Subtype.ext
      simp only [z, Subgroup.coe_mul, map_mul]
      rw [mo308539_c_eq s c hc]
      have hcomm := mo308539_central (zmem h) (s (P g))⁻¹
      calc g * h * (s (P g * P h))⁻¹
          = g * ((s (P g))⁻¹ * (h * (s (P h))⁻¹)) * (s (P g) * s (P h) *
              (s (P g * P h))⁻¹) := by rw [hcomm]; group
        _ = g * (s (P g))⁻¹ * (h * (s (P h))⁻¹) * (s (P g) * s (P h) *
              (s (P g * P h))⁻¹) := by group
    have hom : ∀ g h, F₀ (g * h) = F₀ g * F₀ h := by
      intro g h
      have hxy : (α (c (P g) (P h)) : G) * (t (P g * P h) : G) =
          (t (P g) : G) * (t (P h) : G) * (c (β (P g)) (β (P h)) : G) := by
        have := congrArg Subtype.val (ht (P g) (P h))
        simpa only [Subgroup.coe_mul] using this
      simp only [F₀]
      rw [hzmul, map_mul P, map_mul α, map_mul α, Subgroup.coe_mul, Subgroup.coe_mul, map_mul β]
      set A : G := (α (z g) : G)
      set B : G := (α (z h) : G)
      set tx : G := (t (P g) : G)
      set ty : G := (t (P h) : G)
      have hB : B ∈ Subgroup.center G := (α (z h)).2
      have hty : ty ∈ Subgroup.center G := (t (P h)).2
      have hBt : B * tx = tx * B := (mo308539_central hB tx).symm
      have hcomm := mo308539_central (Subgroup.mul_mem _ hB hty) (s (β (P g)))
      rw [mo308539_c_eq s c hc] at hxy
      calc A * B * (α (c (P g) (P h)) : G) * (t (P g * P h) : G) * s (β (P g) * β (P h))
          = A * B * ((α (c (P g) (P h)) : G) * (t (P g * P h) : G)) *
              s (β (P g) * β (P h)) := by group
        _ = A * (B * tx) * ty * s (β (P g)) * s (β (P h)) := by rw [hxy]; group
        _ = A * (tx * B) * ty * s (β (P g)) * s (β (P h)) := by rw [hBt]
        _ = A * tx * ((B * ty) * s (β (P g))) * s (β (P h)) := by group
        _ = A * tx * (s (β (P g)) * (B * ty)) * s (β (P h)) := by rw [← hcomm]
        _ = A * tx * s (β (P g)) * (B * ty * s (β (P h))) := by group
    have PF : ∀ g, P (F₀ g) = β (P g) := by
      intro g
      simp only [F₀, map_mul, Pc (α (z g)).2, Pc (t (P g)).2, hsP, one_mul]
    have inj : Function.Injective F₀ := by
      intro g h hgh
      have hx : P g = P h := β.injective (by rw [← PF, ← PF, hgh])
      have e : (α (z g) : G) = (α (z h) : G) := by
        simp only [F₀] at hgh
        rw [hx] at hgh
        exact mul_right_cancel (mul_right_cancel hgh)
      have e2 : z g = z h := α.injective (Subtype.ext e)
      rw [← hz g, ← hz h, e2, hx]
    have surj : Function.Surjective F₀ := by
      intro h
      let x := β.symm (P h)
      let w : Subgroup.center G := α.symm (z h * (t x)⁻¹)
      refine ⟨(w : G) * s x, ?_⟩
      have hPg : P ((w : G) * s x) = x := by rw [map_mul, Pc w.2, hsP, one_mul]
      have hzg : z ((w : G) * s x) = w := by
        apply Subtype.ext
        simp only [z]
        rw [hPg]; group
      simp only [F₀]
      rw [hzg, hPg, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, Subgroup.coe_mul,
        Subgroup.coe_inv]
      calc (z h : G) * (t x : G)⁻¹ * (t x : G) * s (P h) = (z h : G) * s (P h) := by group
        _ = h := hz h
    let F : G ≃* G := MulEquiv.ofBijective (MonoidHom.mk' F₀ hom) ⟨inj, surj⟩
    refine ⟨F, fun w => ?_⟩
    show F₀ (w : G) = (α w : G)
    have hw1 : P (w : G) = 1 := Pc w.2
    have s1mem : s 1 ∈ Subgroup.center G := by
      rw [← QuotientGroup.eq_one_iff]; exact hsP 1
    let w1 : Subgroup.center G := ⟨s 1, s1mem⟩
    have hc11 : c 1 1 = w1 := by
      apply Subtype.ext
      rw [mo308539_c_eq s c hc]
      simp [w1]
    have hβ1 : β 1 = 1 := map_one β
    have h11 := congrArg Subtype.val (ht 1 1)
    rw [hβ1, mul_one, hc11] at h11
    simp only [Subgroup.coe_mul] at h11
    have ht1 : (t 1 : G) * (w1 : G) = (w1 : G) * (t 1 : G) := mo308539_central s1mem _
    have hα1 : (α w1 : G) = (t 1 : G) * (w1 : G) := by
      have : (α w1 : G) * (t 1 : G) = (t 1 : G) * (w1 : G) * (t 1 : G) := by
        rw [h11, mul_assoc, mul_assoc, ht1]
      exact mul_right_cancel this
    have hzw : z (w : G) = w * w1⁻¹ := by
      apply Subtype.ext
      simp only [z, hw1, Subgroup.coe_mul, Subgroup.coe_inv, w1]
    simp only [F₀]
    rw [hzw, hw1, hβ1, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hα1]
    show (α w : G) * ((t 1 : G) * (w1 : G))⁻¹ * (t 1 : G) * (w1 : G) = (α w : G)
    group
