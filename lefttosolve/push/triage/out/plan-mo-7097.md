# mo-7097 (DISPROVE; feasibility 7)
Formal claim (main): for EVERY compact Hausdorff topological group G (G : Type), every finite subgroup H, every n and every
ρ : H →* (E ≃ₗᵢ[ℂ] E) with E := EuclideanSpace ℂ (Fin n), there is π : G →* (E ≃ₗᵢ[ℂ] E) of the SAME dimension with
IsContinuousUnitaryRep π and UnitaryEquiv (π.comp H.subtype) ρ, where
UnitaryEquiv ρ₁ ρ₂ := ∃ U : E ≃ₗᵢ[ℂ] E, ∀ h v, U (ρ₁ h v) = ρ₂ h (U v).
FALSE. Genuine counterexample (finite groups are compact): G = S₄ (discrete), H = {1, z}, z = (0 1)(2 3), n = 1, ρ(z) = -1.
Every 1-dimensional representation of S₄ kills commutators and z = a b a⁻¹ b⁻¹, so π(z) = 1 ≠ ρ(z) up to conjugation.
Target: `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_7097.main)`.

## Mathematics
(1) E := EuclideanSpace ℂ (Fin 1). Every ℂ-linear f : E → E is scalar: f v = (f e) 0 • v with e := EuclideanSpace.single 0 1.
(2) Hence any two elements of the group (E ≃ₗᵢ[ℂ] E) commute.
(3) So for any hom π : G →* (E ≃ₗᵢ[ℂ] E): π (a * b * a⁻¹ * b⁻¹) = 1.
(4) In Perm (Fin 4): with a := swap 2 3, b := swap 0 2 * swap 1 3, z := swap 0 1 * swap 2 3: a * b * a⁻¹ * b⁻¹ = z (Python-checked with
    composition convention (p*q) i = p (q i), the Mathlib convention; if `decide` disagrees swap a and b or use b * a * b⁻¹ * a⁻¹). z ≠ 1, z * z = 1.
(5) H := {1, z}; ρ : H →* (E ≃ₗᵢ[ℂ] E), ρ h := if (h : Perm (Fin 4)) = 1 then 1 else LinearIsometryEquiv.neg ℂ.
(6) If U (π z v) = ρ ⟨z,_⟩ (U v) for all v, then U v = -(U v), so U v = 0, so v = 0 for all v; contradiction with e ≠ 0.

## Lean steps
namespace OMA.Helpers
 abbrev E1 := EuclideanSpace ℂ (Fin 1)
 lemma scalar (f : E1 ≃ₗᵢ[ℂ] E1) (v : E1) : f v = (v 0) • f (EuclideanSpace.single 0 1).
   Proof: have hv : v = (v 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℂ) := by ext i; fin_cases i; simp   (EuclideanSpace.single_apply, PiLp.smul_apply)
          conv_lhs => rw [hv]; rw [map_smul].
 lemma comm (f g : E1 ≃ₗᵢ[ℂ] E1) : f * g = g * f.
   ext v (LinearIsometryEquiv.ext) ; simp only [LinearIsometryEquiv.coe_mul, Function.comp]  (LinearIsometry.lean:792);
   rw [scalar g v, map_smul, scalar f (g e), scalar f v, map_smul, scalar g (f e)] then smul_smul, mul_comm.
   Cleaner: define c f := (f e) 0 and prove f v = c f • v (ext i; fin_cases i; simp using scalar); then both sides = (c f * c g) • v.
 lemma comm_one (π : Perm (Fin 4) →* (E1 ≃ₗᵢ[ℂ] E1)) (a b) : π (a * b * a⁻¹ * b⁻¹) = 1 := by
   simp only [map_mul, map_inv]; rw [comm (π a) (π b)]; group    (or: mul_inv_cancel_right etc.)
 def zz : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
 def HH : Subgroup (Perm (Fin 4)) where
   carrier := {1, zz}; one_mem' := Or.inl rfl
   mul_mem' := by rintro x y (rfl|rfl) (rfl|rfl) <;> simp [zz_mul_self] ...   (prove zz * zz = 1 by decide first)
   inv_mem' := by rintro x (rfl|rfl) <;> simp [zz_inv] ...                     (zz⁻¹ = zz by decide)
 def rho : HH →* (E1 ≃ₗᵢ[ℂ] E1) where
   toFun h := if (h : Perm (Fin 4)) = 1 then 1 else LinearIsometryEquiv.neg ℂ
   map_one' := by simp
   map_mul' := by rintro ⟨x, (rfl|rfl)⟩ ⟨y, (rfl|rfl)⟩ <;> simp [zz_ne_one, zz_mul_self] ; last case needs neg * neg = 1:
                 ext v; simp [LinearIsometryEquiv.coe_neg]   (LinearIsometry.lean:986: ⇑(neg R) = fun x => -x)
end
Main:
 intro h
 letI : TopologicalSpace (Equiv.Perm (Fin 4)) := ⊥
 haveI : DiscreteTopology (Equiv.Perm (Fin 4)) := ⟨rfl⟩
 -- instances then found: Finite.compactSpace (Compact.lean:1090), DiscreteTopology → T2Space,
 -- topologicalGroup_of_discreteTopology (Topology/Algebra/Group/Basic.lean:275), Finite ↥HH (Subtype.finite).
 obtain ⟨π, -, U, hU⟩ := h (Equiv.Perm (Fin 4)) HH 1 rho      -- if elaboration of instance args fails, use @h _ _ _ _ _ _ HH _ 1 rho
 have hz : π zz = 1 := by rw [show zz = a * b * a⁻¹ * b⁻¹ by decide]; exact comm_one π a b
 have key := hU ⟨zz, Or.inr rfl⟩ (EuclideanSpace.single 0 1)
 -- (π.comp HH.subtype) ⟨zz,_⟩ = π zz = 1; rho ⟨zz,_⟩ = neg (if_neg zz_ne_one)
 simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, hz, LinearIsometryEquiv.coe_one, id] at key   -- key : U e = (rho ⟨zz,_⟩) (U e)
 have : U e = -(U e) := by simpa [rho, zz_ne_one, LinearIsometryEquiv.coe_neg] using key
 have hUe : U e = 0 := by  (self_eq_neg ℂ _).mp this   (or: have := congrArg (· + U e) this; simpa [two_smul] ...)
 have he : e = 0 := by simpa using (U.map_eq_zero_iff).mp hUe  (LinearIsometryEquiv.map_eq_zero_iff / U.injective)
 exact absurd (congrFun he 0) (by simp)   -- e 0 = 1 ≠ 0

## Pitfalls
- The statement binds G : Type with instance arguments; in `¬ (type_of% @main)` the hypothesis h takes them as instance-implicit:
  provide the topology by letI BEFORE applying h. The Group instance on Perm is the standard one.
- `decide` on Perm (Fin 4) identities is fine (24 elements). No native_decide.
- `[Finite H]`: coercion H ↦ ↥H; instance from Finite (Perm (Fin 4)).
- IsContinuousUnitaryRep is not needed (discarded).
Size: ~70-110 lines.
Flag risk: medium-high: the universal claim is false already for finite groups (classical: characters of H ⊄ [G,G]-trivial ones), so
reviewers may reject the statement as a mis-statement of the MO question (which asks WHEN restriction is essentially surjective).
