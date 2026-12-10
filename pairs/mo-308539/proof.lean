import OMAStatements.S_mo_308539
import Mathlib

namespace OMA.Helpers.CentralExtAut

variable {G : Type*} [Group G]


theorem comm_of_mem {z : G} (hz : z ∈ Subgroup.center G) (g : G) : g * z = z * g :=
  Subgroup.mem_center_iff.mp hz g

theorem div_mem_of_eq {x y : G} (h : (QuotientGroup.mk' (Subgroup.center G)) x = (QuotientGroup.mk' (Subgroup.center G)) y) : x * y⁻¹ ∈ Subgroup.center G := by
  have := (QuotientGroup.eq_iff_div_mem (N := Subgroup.center G) (x := x) (y := y)).mp h
  rwa [div_eq_mul_inv] at this

theorem mk_one_of_mem {z : G} (hz : z ∈ Subgroup.center G) :
    QuotientGroup.mk' (Subgroup.center G) z = 1 := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hz

/-- Forward direction. -/
theorem fwd (α : (Subgroup.center G) ≃* (Subgroup.center G)) (s : G ⧸ (Subgroup.center G) → G) (hs : ∀ x, (QuotientGroup.mk' (Subgroup.center G)) (s x) = x)
    (c : G ⧸ (Subgroup.center G) → G ⧸ (Subgroup.center G) → (Subgroup.center G)) (hc : ∀ x y, s x * s y = (c x y : G) * s (x * y))
    (F : G ≃* G) (hF : ∀ z : (Subgroup.center G), F z = (α z : G)) :
    ∃ (β : G ⧸ (Subgroup.center G) ≃* G ⧸ (Subgroup.center G)) (t : G ⧸ (Subgroup.center G) → (Subgroup.center G)), ∀ x y,
      α (c x y) * t (x * y) = t x * t y * c (β x) (β y) := by
  have hmap : (Subgroup.center G).map (F : G →* G) = Subgroup.center G := by
    ext g
    constructor
    · rintro ⟨z, hz, rfl⟩
      have := hF ⟨z, hz⟩
      change F z ∈ Subgroup.center G
      rw [this]
      exact (α ⟨z, hz⟩).property
    · intro hg
      refine ⟨(α.symm ⟨g, hg⟩ : G), (α.symm ⟨g, hg⟩).property, ?_⟩
      have := hF (α.symm ⟨g, hg⟩)
      simp only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at this ⊢
      exact this
  let β : G ⧸ (Subgroup.center G) ≃* G ⧸ (Subgroup.center G) := QuotientGroup.congr (Subgroup.center G) (Subgroup.center G) F hmap
  have hβ : ∀ g : G, β ((QuotientGroup.mk' (Subgroup.center G)) g) = (QuotientGroup.mk' (Subgroup.center G)) (F g) := fun g => rfl
  have tmem : ∀ x, F (s x) * (s (β x))⁻¹ ∈ Subgroup.center G := by
    intro x
    apply div_mem_of_eq
    rw [hs, ← hβ, hs]
  let t : G ⧸ (Subgroup.center G) → (Subgroup.center G) := fun x => ⟨F (s x) * (s (β x))⁻¹, tmem x⟩
  refine ⟨β, t, fun x y => ?_⟩
  apply Subtype.ext
  simp only [Subgroup.coe_mul, t]
  rw [← hF (c x y)]
  have e1 : F (c x y : G) * F (s (x * y)) = F (s x) * F (s y) := by
    rw [← map_mul, ← map_mul, hc]
  have e2 := hc (β x) (β y)
  have hm : s (β (x * y)) = (c (β x) (β y) : G)⁻¹ * (s (β x) * s (β y)) := by
    rw [map_mul, e2]; group
  have hcomm := comm_of_mem (tmem y) (s (β x))⁻¹
  calc F (c x y : G) * (F (s (x * y)) * (s (β (x * y)))⁻¹)
      = F (s x) * F (s y) * (s (β (x * y)))⁻¹ := by rw [← mul_assoc, e1]
    _ = F (s x) * F (s y) * ((s (β y))⁻¹ * (s (β x))⁻¹ * (c (β x) (β y) : G)) := by
        rw [hm]; group
    _ = F (s x) * ((s (β x))⁻¹ * (F (s y) * (s (β y))⁻¹)) * (c (β x) (β y) : G) := by
        rw [hcomm]; group
    _ = F (s x) * (s (β x))⁻¹ * (F (s y) * (s (β y))⁻¹) * (c (β x) (β y) : G) := by group

/-- Backward direction. -/
theorem bwd (α : (Subgroup.center G) ≃* (Subgroup.center G)) (s : G ⧸ (Subgroup.center G) → G) (hs : ∀ x, (QuotientGroup.mk' (Subgroup.center G)) (s x) = x)
    (c : G ⧸ (Subgroup.center G) → G ⧸ (Subgroup.center G) → (Subgroup.center G)) (hc : ∀ x y, s x * s y = (c x y : G) * s (x * y))
    (β : G ⧸ (Subgroup.center G) ≃* G ⧸ (Subgroup.center G)) (t : G ⧸ (Subgroup.center G) → (Subgroup.center G))
    (ht : ∀ x y, α (c x y) * t (x * y) = t x * t y * c (β x) (β y)) :
    ∃ F : G ≃* G, ∀ z : (Subgroup.center G), F z = (α z : G) := by
  have zmem : ∀ g : G, g * (s ((QuotientGroup.mk' (Subgroup.center G)) g))⁻¹ ∈ Subgroup.center G := fun g =>
    div_mem_of_eq (by rw [hs])
  let zz : G → (Subgroup.center G) := fun g => ⟨g * (s ((QuotientGroup.mk' (Subgroup.center G)) g))⁻¹, zmem g⟩
  have hzz : ∀ g, g = (zz g : G) * s ((QuotientGroup.mk' (Subgroup.center G)) g) := fun g => by simp [zz]
  -- facts at the identity
  have s1mem : s 1 ∈ Subgroup.center G := by
    have := hs 1
    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
  have c11 : (c 1 1 : G) = s 1 := by
    have := hc 1 1
    rw [mul_one] at this
    exact (mul_right_cancel this).symm
  have hα1 : (α ⟨s 1, s1mem⟩ : G) = (t 1 : G) * s 1 := by
    have hc11 : c 1 1 = ⟨s 1, s1mem⟩ := Subtype.ext c11
    have h := congrArg Subtype.val (ht 1 1)
    simp only [mul_one, map_one, hc11, Subgroup.coe_mul] at h
    have k : (t 1 : G) * (t 1 : G) * s 1 = (t 1 : G) * s 1 * (t 1 : G) := by
      rw [mul_assoc, mul_assoc, comm_of_mem (t 1).property (s 1)]
    exact mul_right_cancel (h.trans k)
  let Fm : G → G := fun g => (α (zz g) : G) * (t ((QuotientGroup.mk' (Subgroup.center G)) g) : G) * s (β ((QuotientGroup.mk' (Subgroup.center G)) g))
  have hmul : ∀ g h, Fm (g * h) = Fm g * Fm h := by
    intro g h
    set q := (QuotientGroup.mk' (Subgroup.center G)) g
    set r := (QuotientGroup.mk' (Subgroup.center G)) h
    have hgh : (QuotientGroup.mk' (Subgroup.center G)) (g * h) = q * r := map_mul _ _ _
    have hz : zz (g * h) = zz g * zz h * c q r := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul]
      have e : (zz (g * h) : G) = g * h * (s (q * r))⁻¹ := by simp [zz, hgh]
      rw [e]
      have hgq : g = (zz g : G) * s q := hzz g
      have hhr : h = (zz h : G) * s r := hzz h
      have hcq := hc q r
      calc g * h * (s (q * r))⁻¹
          = (zz g : G) * s q * ((zz h : G) * s r) * (s (q * r))⁻¹ := by
            conv_lhs => rw [hgq, hhr]
        _ = (zz g : G) * (s q * (zz h : G)) * s r * (s (q * r))⁻¹ := by group
        _ = (zz g : G) * ((zz h : G) * s q) * s r * (s (q * r))⁻¹ := by
            rw [comm_of_mem (zz h).property (s q)]
        _ = (zz g : G) * (zz h : G) * (s q * s r) * (s (q * r))⁻¹ := by group
        _ = (zz g : G) * (zz h : G) * (c q r : G) := by rw [hcq]; group
    have hT := congrArg Subtype.val (ht q r)
    simp only [Subgroup.coe_mul] at hT
    have hcb := hc (β q) (β r)
    simp only [Fm]
    rw [hz, hgh, map_mul, map_mul, map_mul]
    simp only [Subgroup.coe_mul]
    -- central elements: α (zz g), α (zz h), t q, t r, c values
    have cA := (α (zz g)).property
    have cB := (α (zz h)).property
    have cC := (α (c q r)).property
    have cTq := (t q).property
    have cTr := (t r).property
    have cD := (c (β q) (β r)).property
    have cTqr := (t (q * r)).property
    calc (α (zz g) : G) * (α (zz h) : G) * (α (c q r) : G) * (t (q * r) : G) *
          s (β q * β r)
        = (α (zz g) : G) * (α (zz h) : G) * ((α (c q r) : G) * (t (q * r) : G)) *
          s (β q * β r) := by group
      _ = (α (zz g) : G) * (α (zz h) : G) * ((t q : G) * (t r : G) * (c (β q) (β r) : G)) *
          s (β q * β r) := by rw [hT]
      _ = (α (zz g) : G) * (α (zz h) : G) * (t q : G) * (t r : G) *
          ((c (β q) (β r) : G) * s (β q * β r)) := by group
      _ = (α (zz g) : G) * (α (zz h) : G) * (t q : G) * (t r : G) *
          (s (β q) * s (β r)) := by rw [hcb]
      _ = (α (zz g) : G) * (t q : G) * s (β q) * ((α (zz h) : G) * (t r : G) * s (β r)) := by
          have k1 : s (β q) * ((α (zz h) : G) * (t r : G)) =
              ((α (zz h) : G) * (t r : G)) * s (β q) :=
            comm_of_mem (Subgroup.mul_mem _ cB cTr) _
          have k2 : (t q : G) * (α (zz h) : G) = (α (zz h) : G) * (t q : G) :=
            comm_of_mem cB _
          calc (α (zz g) : G) * (α (zz h) : G) * (t q : G) * (t r : G) * (s (β q) * s (β r))
              = (α (zz g) : G) * ((α (zz h) : G) * (t q : G)) * (t r : G) *
                (s (β q) * s (β r)) := by group
            _ = (α (zz g) : G) * ((t q : G) * (α (zz h) : G)) * (t r : G) *
                (s (β q) * s (β r)) := by rw [k2]
            _ = (α (zz g) : G) * (t q : G) * (((α (zz h) : G) * (t r : G)) * s (β q)) *
                s (β r) := by group
            _ = (α (zz g) : G) * (t q : G) * (s (β q) * ((α (zz h) : G) * (t r : G))) *
                s (β r) := by rw [k1]
            _ = _ := by group
  let Fh : G →* G := { toFun := Fm, map_one' := ?_, map_mul' := hmul }
  swap
  · -- Fm 1 = 1
    simp only [Fm]
    have hz1 : zz 1 = (⟨s 1, s1mem⟩ : (Subgroup.center G))⁻¹ := by
      apply Subtype.ext; simp [zz]
    rw [hz1, map_inv, map_one, map_one, Subgroup.coe_inv, hα1]
    rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (t 1 : G)⁻¹, inv_mul_cancel,
      one_mul, inv_mul_cancel]
  have hπF : ∀ g, (QuotientGroup.mk' (Subgroup.center G)) (Fm g) = β ((QuotientGroup.mk' (Subgroup.center G)) g) := by
    intro g
    simp only [Fm, map_mul, hs]
    rw [mk_one_of_mem (α (zz g)).property, mk_one_of_mem (t ((QuotientGroup.mk' (Subgroup.center G)) g)).property, one_mul, one_mul]
  have inj : Function.Injective Fh := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hq : (QuotientGroup.mk' (Subgroup.center G)) g = 1 := by
      have := hπF g
      change (QuotientGroup.mk' (Subgroup.center G)) (Fh g) = _ at this
      rw [hg, map_one] at this
      exact β.injective (this.symm.trans (map_one β).symm)
    change Fm g = 1 at hg
    simp only [Fm, hq, map_one] at hg
    have h2 : (α (zz g) : G) * (α ⟨s 1, s1mem⟩ : G) = 1 := by
      rw [hα1, ← mul_assoc]; exact hg
    have h3 : α (zz g * ⟨s 1, s1mem⟩) = 1 := by
      apply Subtype.ext; simpa using h2
    have h4 : zz g * ⟨s 1, s1mem⟩ = 1 := by
      rw [← map_one α] at h3; exact α.injective h3
    have h5 := congrArg Subtype.val h4
    simp only [Subgroup.coe_mul, Subgroup.coe_one, zz, hq] at h5
    simpa using h5
  have surj : Function.Surjective Fh := by
    intro h
    set q := β.symm ((QuotientGroup.mk' (Subgroup.center G)) h)
    have hm : h * (s (β q))⁻¹ * (t q : G)⁻¹ ∈ Subgroup.center G := by
      apply Subgroup.mul_mem
      · apply div_mem_of_eq; rw [hs]; simp [q]
      · exact Subgroup.inv_mem _ (t q).property
    let z : (Subgroup.center G) := α.symm ⟨_, hm⟩
    refine ⟨(z : G) * s q, ?_⟩
    change Fm ((z : G) * s q) = h
    have hπ : (QuotientGroup.mk' (Subgroup.center G)) ((z : G) * s q) = q := by
      rw [map_mul, hs, mk_one_of_mem z.property, one_mul]
    have hzz : zz ((z : G) * s q) = z := by
      apply Subtype.ext; simp [zz, hπ]
    simp only [Fm, hπ, hzz, z, MulEquiv.apply_symm_apply]
    group
  refine ⟨MulEquiv.ofBijective Fh ⟨inj, surj⟩, fun z => ?_⟩
  change Fm z = _
  have hq : (QuotientGroup.mk' (Subgroup.center G)) (z : G) = 1 := mk_one_of_mem z.property
  have hzz : zz z = z * (⟨s 1, s1mem⟩ : (Subgroup.center G))⁻¹ := by
    apply Subtype.ext; simp [zz, hq]
  simp only [Fm, hq, hzz, map_mul, map_inv, map_one, Subgroup.coe_mul, Subgroup.coe_inv, hα1]
  group

end OMA.Helpers.CentralExtAut

open OMA.Helpers.CentralExtAut in
theorem OMA.solution : type_of% @OMA.S_mo_308539.main := by
  intro G _ α s hs c hc
  exact ⟨fun ⟨F, hF⟩ => fwd α s hs c hc F hF, fun ⟨β, t, ht⟩ => bwd α s hs c hc β t ht⟩
